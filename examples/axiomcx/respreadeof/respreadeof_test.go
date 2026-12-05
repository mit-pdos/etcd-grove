// Package respreadeof is the review's Go check of http.respRead_spec's EOF clause (Proof/net/http/
// Boundary.lean; T1 (B) of notes/ttlhttp-plan.md, 2026-12-05; notes/axiom-review/http-respread-eof.md):
// a response body's Read that returns io.EOF, for any method but HEAD, gives
// □ (H.proto R.host).resp R γk st (r ++ ys): the bytes delivered are a state of which the handler's specs
// ASKED resp (respWriteHeader_spec: resp st []; respWrite_spec: resp (st.getD 200) (w ++ bs), before the
// Write; Error_spec: resp code (msg ++ "\n")), or a server-made answer of srvAnswers (Proto.srvOk).
//
// examples/axiomcx/readallresp's TestReadAllEOFWhole compares the bytes read with the bytes the writes
// REPORTED written (the writer's recorded state). That is not the same set: a Write that fails records
// w ++ bs.take k but asked resp only of w ++ bs. This package tracks the asked states themselves
// (asker below) and checks, at every io.EOF, that (status, bytes read) is one of them.
//
// TestGap* PASS when Go shows the gap (an io.EOF at a state no spec asked resp of): they are the
// review's findings. TestEOFAsked checks the clause on the control cases (PASS: every io.EOF at an asked
// state).
//
// Run: cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/respreadeof/ -v -timeout 300s
package respreadeof

import (
	"bytes"
	"crypto/tls"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
)

// asker records what the handler's specs asked resp of, as (status, body) pairs, and the writer's
// state as respWrite_spec records it (st, w ++ bs.take k).
type asker struct {
	mu    sync.Mutex
	st    int // 0: not set (respWriter none)
	w     []byte
	asked map[string]bool
	done  chan struct{}
}

func key(st int, b []byte) string { return fmt.Sprintf("%d:%q", st, b) }

func (a *asker) ask(st int, b []byte) {
	a.mu.Lock()
	a.asked[key(st, b)] = true
	a.mu.Unlock()
}

// writeHeader is respWriteHeader_spec: asks resp st [].
func (a *asker) writeHeader(w http.ResponseWriter, st int) {
	a.ask(st, nil)
	a.mu.Lock()
	a.st = st
	a.mu.Unlock()
	w.WriteHeader(st)
}

// write is respWrite_spec: asks resp (st.getD 200) (w ++ bs), then records w ++ bs[:n].
func (a *asker) write(w http.ResponseWriter, bs []byte) (int, error) {
	a.mu.Lock()
	st := a.st
	if st == 0 {
		st = 200
	}
	a.asked[key(st, append(append([]byte(nil), a.w...), bs...))] = true
	a.mu.Unlock()
	n, err := w.Write(bs)
	a.mu.Lock()
	a.st = st
	a.w = append(a.w, bs[:n]...)
	a.mu.Unlock()
	return n, err
}

// httpError is Error_spec: asks resp code (msg ++ "\n"); the spec records that state.
func (a *asker) httpError(w http.ResponseWriter, msg string, code int) {
	a.ask(code, []byte(msg+"\n"))
	a.mu.Lock()
	a.st = code
	a.w = []byte(msg + "\n")
	a.mu.Unlock()
	http.Error(w, msg, code)
}

func (a *asker) isAsked(st int, b []byte) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	return a.asked[key(st, b)]
}

func (a *asker) state() (int, []byte) {
	a.mu.Lock()
	defer a.mu.Unlock()
	return a.st, append([]byte(nil), a.w...)
}

func flush(w http.ResponseWriter) { w.(http.Flusher).Flush() }

func rep(c byte, n int) []byte { return bytes.Repeat([]byte{c}, n) }

type tcase struct {
	name    string
	method  string
	handler func(a *asker, w http.ResponseWriter, req *http.Request)
}

type client struct {
	name string
	h2   bool
	mk   func(ts *httptest.Server) (*http.Client, error)
}

var clients = []client{
	{name: "h1", mk: func(ts *httptest.Server) (*http.Client, error) {
		return &http.Client{Transport: &http.Transport{}}, nil
	}},
	{name: "etcd", mk: func(ts *httptest.Server) (*http.Client, error) {
		rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
		return &http.Client{Transport: rt}, err
	}},
	{name: "h2", h2: true, mk: func(ts *httptest.Server) (*http.Client, error) { return ts.Client(), nil }},
}

// outcome of one request.
type outcome struct {
	status int
	got    []byte
	rerr   error // io.ReadAll's error: nil iff a Read returned io.EOF
	noResp error
	a      *asker
}

// eofUnasked: the Read returned io.EOF (not HEAD) at a (status, bytes) no spec asked resp of.
func (o outcome) eofUnasked(method string) bool {
	return o.noResp == nil && o.rerr == nil && method != "HEAD" && !o.a.isAsked(o.status, o.got)
}

func (o outcome) String() string {
	if o.noResp != nil {
		return fmt.Sprintf("no response: %v", o.noResp)
	}
	st, w := o.a.state()
	return fmt.Sprintf("status %d, read %d bytes %q, ReadAll err %v; writer state (%d, %d bytes)",
		o.status, len(o.got), trunc(o.got), o.rerr, st, len(w))
}

func trunc(b []byte) string {
	if len(b) > 24 {
		return string(b[:24]) + "..."
	}
	return string(b)
}

func runCase(t *testing.T, cl client, c tcase) outcome {
	a := &asker{asked: map[string]bool{}, done: make(chan struct{})}
	ts := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		defer close(a.done)
		c.handler(a, w, req)
	}))
	ts.Config.ErrorLog = nil
	if cl.h2 {
		ts.EnableHTTP2 = true
		ts.StartTLS()
	} else {
		ts.Start()
	}
	defer ts.Close()
	hc, err := cl.mk(ts)
	if err != nil {
		t.Fatal(err)
	}
	m := c.method
	if m == "" {
		m = "GET"
	}
	var body io.Reader
	if m == "POST" {
		body = bytes.NewReader(rep('q', 5000))
	}
	req, _ := http.NewRequest(m, ts.URL+"/x", body)
	resp, err := hc.Do(req)
	if err != nil {
		waitDone(t, a)
		return outcome{noResp: err, a: a}
	}
	got, rerr := io.ReadAll(resp.Body)
	resp.Body.Close()
	waitDone(t, a)
	o := outcome{status: resp.StatusCode, got: got, rerr: rerr, a: a}
	t.Logf("%s/%s: %s", cl.name, c.name, o)
	return o
}

func waitDone(t *testing.T, a *asker) {
	select {
	case <-a.done:
	case <-time.After(20 * time.Second):
		t.Fatalf("handler not done")
	}
}

// ---------------------------------------------------------------------------------------------------
// Finding 1: a first Write that fails with n = 0 commits status 200 and the empty body, of which no
// spec asked resp. respWrite_spec asks resp 200 ("" ++ bs) and records (some 200, "" ++ bs.take 0).
// Go (server.go:1679-1706): write calls WriteHeader(StatusOK) first, then returns 0, ErrContentLength
// when the handler's declared Content-Length is exceeded. With "Content-Length: 0" (canonical key, a
// value hdrValOk admits: respHdrsOk holds) the client reads a complete empty body: io.EOF at [].

var gapCL0 = tcase{name: "cl0-write", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
	w.Header().Set("Content-Length", "0")
	n, err := a.write(w, []byte("abc"))
	if n != 0 || err == nil {
		panic(fmt.Sprintf("cl0-write: expected 0, ErrContentLength; got %d, %v", n, err))
	}
}}

func TestGapContentLengthZero(t *testing.T) {
	for _, cl := range clients {
		o := runCase(t, cl, gapCL0)
		if o.eofUnasked("GET") {
			t.Logf("GAP %s: io.EOF at (%d, %q), asked only (200, \"abc\")", cl.name, o.status, o.got)
			continue
		}
		if cl.h2 {
			// HTTP/2 does not check a declared Content-Length of 0 (sentContentLen != 0) on the server
			// side; the client then refuses the DATA frame: no io.EOF.
			t.Logf("%s: no gap (%s)", cl.name, o)
			continue
		}
		t.Errorf("%s: expected the gap, got %s", cl.name, o)
	}
}

// ---------------------------------------------------------------------------------------------------
// Finding 2: http.Error with a status that has no body (204, 304). Error_spec asks resp code
// (msg ++ "\n") and records it; Go (server.go:2373) calls WriteHeader(code) and fmt.Fprintln(w, msg),
// whose Write returns 0, ErrBodyNotAllowed (bodyAllowedForStatus). The client reads an empty body and
// io.EOF: (code, []) was never asked (Error_spec allows 200 ≤ code ≤ 999).

func gapError(code int) tcase {
	return tcase{name: fmt.Sprintf("error-%d", code), handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.httpError(w, "gone", code)
	}}
}

func TestGapErrorNoBodyStatus(t *testing.T) {
	for _, code := range []int{204, 304} {
		for _, cl := range clients {
			o := runCase(t, cl, gapError(code))
			if !o.eofUnasked("GET") {
				t.Errorf("%s/error-%d: expected the gap, got %s", cl.name, code, o)
				continue
			}
			t.Logf("GAP %s: io.EOF at (%d, %q), asked only (%d, \"gone\\n\")", cl.name, o.status, o.got, code)
		}
	}
}

// ---------------------------------------------------------------------------------------------------
// Finding 3: a close-delimited body cut by a panic. A handler-set "Transfer-Encoding: identity"
// (canonical, respHdrsOk admits it) makes Go's HTTP/1.1 server send no length and close the connection
// after the reply (server.go:1534-1537). On a panic, conn.serve's recover closes the connection
// (c.close(): finalFlush flushes the connection's bufio.Writer, server.go:1792-1812), but not the
// response's own 2048-byte bufio.Writer: the client reads to the connection's EOF, i.e. io.EOF, having
// received exactly the bytes the response's buffer had passed on. A Write that overflows that buffer
// passes on part of its bytes (bufio.Writer.Write fills the buffer and flushes it): after
// Write(100 x) and Write(3000 y) the client reads 100 x and 1948 y, a state no Write asked of
// (asked: 100 x; 100 x + 3000 y). handlerDone's first arm admits a panic after the commit.

func gapIdentity(p any) tcase {
	return tcase{name: fmt.Sprintf("identity-split-panic(%v)", p), handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Transfer-Encoding", "identity")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		panic(p)
	}}
}

func TestGapIdentityPanic(t *testing.T) {
	for _, p := range []any{http.ErrAbortHandler, "handler bug"} {
		for _, cl := range clients {
			o := runCase(t, cl, gapIdentity(p))
			if cl.h2 {
				// HTTP/2 resets the stream on a panic: an error, no io.EOF.
				if o.eofUnasked("GET") {
					t.Errorf("%s: unexpected gap on HTTP/2: %s", cl.name, o)
				}
				continue
			}
			if !o.eofUnasked("GET") {
				t.Errorf("%s/%v: expected the gap, got %s", cl.name, p, o)
				continue
			}
			t.Logf("GAP %s: io.EOF after %d x and %d y", cl.name, bytes.Count(o.got, []byte("x")), bytes.Count(o.got, []byte("y")))
		}
	}
}

// ---------------------------------------------------------------------------------------------------
// The controls: every io.EOF at an asked state, or at a server-made answer (srvAnswers).

var controls = []tcase{
	{name: "write-return", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, []byte("hello"))
		a.write(w, rep('z', 10000))
	}},
	{name: "empty-write", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, nil)
	}},
	{name: "writeheader-only", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.writeHeader(w, 202)
	}},
	{name: "writeheader-204-write", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.writeHeader(w, 204)
		a.write(w, []byte("not allowed"))
	}},
	{name: "writeheader-304-write", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.writeHeader(w, 304)
		a.write(w, []byte("not allowed"))
	}},
	{name: "error-500", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.httpError(w, "bad", 500)
	}},
	{name: "error-500-cl-set", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "1") // http.Error deletes it
		a.httpError(w, "bad", 500)
	}},
	{name: "cl-exact-then-over", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "3")
		a.write(w, []byte("abc"))
		a.write(w, []byte("d")) // 0, ErrContentLength: state "abc", asked
	}},
	{name: "cl-crossing-write", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "3")
		a.write(w, []byte("ab"))
		a.write(w, []byte("cd")) // 0, ErrContentLength; written (4) != 3: connection closed
	}},
	{name: "cl-exact-split-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "3100")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		panic("handler bug")
	}},
	{name: "cl-exact-flush-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "3100")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		flush(w)
		panic("handler bug")
	}},
	{name: "chunked-split-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		panic("handler bug")
	}},
	{name: "chunked-flush-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, rep('x', 100))
		flush(w)
		panic(http.ErrAbortHandler)
	}},
	{name: "te-chunked-set", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Transfer-Encoding", "chunked")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
	}},
	{name: "identity-return", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Transfer-Encoding", "identity")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
	}},
	{name: "identity-flush-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Transfer-Encoding", "identity")
		a.write(w, rep('x', 100))
		flush(w)
		panic("handler bug") // EOF at 100 x: asked
	}},
	{name: "connection-close", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Connection", "close")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
	}},
	{name: "connection-close-split-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Connection", "close")
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		panic("handler bug")
	}},
	{name: "maxbytes", method: "POST", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		_, err := io.ReadAll(http.MaxBytesReader(w, req.Body, 100))
		var mb *http.MaxBytesError
		if !errors.As(err, &mb) {
			panic(fmt.Sprintf("maxbytes: %v", err))
		}
		a.write(w, []byte("too large"))
	}},
	{name: "head", method: "HEAD", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, []byte("a HEAD body")) // excluded by the clause
	}},
}

func TestEOFAsked(t *testing.T) {
	for _, cl := range clients {
		for _, c := range controls {
			t.Run(cl.name+"/"+c.name, func(t *testing.T) {
				o := runCase(t, cl, c)
				m := c.method
				if m == "" {
					m = "GET"
				}
				if o.eofUnasked(m) {
					t.Errorf("io.EOF at an unasked state: %s", o)
				}
			})
		}
	}
}

// The server's own answers: io.EOF at the whole body of an srvAnswers pair. A request whose header is
// over the server's MaxHeaderBytes (1 MiB + 4096 slack) gets 431 from conn.serve, close-delimited.
// Go's client sends it (a header value of token bytes); the clause then concerns Proto.srvOk's answer.
func TestSrvAnswerEOF(t *testing.T) {
	srvAnswers := map[string]bool{
		key(431, []byte("431 Request Header Fields Too Large")): true,
	}
	ts := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		t.Errorf("handler ran")
	}))
	defer ts.Close()
	for i := 0; i < 5; i++ {
		req, _ := http.NewRequest("GET", ts.URL+"/x", nil)
		req.Header.Set("X-Big", strings.Repeat("a", 2<<20))
		resp, err := (&http.Client{Transport: &http.Transport{}}).Do(req)
		if err != nil {
			t.Logf("431 run %d: no response (%v)", i, err)
			continue
		}
		got, rerr := io.ReadAll(resp.Body)
		resp.Body.Close()
		t.Logf("431 run %d: status %d, body %q, err %v", i, resp.StatusCode, got, rerr)
		if rerr == nil && !srvAnswers[key(resp.StatusCode, got)] {
			t.Errorf("io.EOF at (%d, %q), not an srvAnswers pair", resp.StatusCode, got)
		}
	}
}

// The error values a response body's Read returns, for errStrOk/io.ptrTyped: their dynamic types
// (logged), and that none has a Format method (errStrOk asks methodSet ty !! "Format" = none).
func TestReadErrTypes(t *testing.T) {
	type formatter interface{ Format(fmt.State, rune) }
	cases := []tcase{
		{name: "chunked-panic", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
			a.write(w, rep('x', 100))
			flush(w)
			panic(http.ErrAbortHandler)
		}},
		{name: "cl-short", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
			w.Header().Set("Content-Length", "1000")
			a.write(w, rep('x', 100))
		}},
	}
	for _, cl := range clients {
		for _, c := range cases {
			o := runCase(t, cl, c)
			if o.rerr == nil {
				t.Errorf("%s/%s: expected an error", cl.name, c.name)
				continue
			}
			for e := o.rerr; e != nil; e = errors.Unwrap(e) {
				_, isF := e.(formatter)
				var ne *net.OpError
				t.Logf("%s/%s: %T (Format: %v, OpError: %v): %v", cl.name, c.name, e, isF, errors.As(e, &ne), e)
				if isF {
					t.Errorf("%T has a Format method", e)
				}
			}
		}
	}
	// A body read after Close, concurrent Close allowed by respCloser.
	ts := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		w.Write(rep('x', 100000))
	}))
	defer ts.Close()
	resp, err := http.Get(ts.URL)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	n, err := resp.Body.Read(make([]byte, 10))
	t.Logf("read after close: %d, %T %v", n, err, err)
	if err == io.EOF || n != 0 {
		t.Errorf("read after close: %d, %v", n, err)
	}
	_ = tls.RecordHeaderError{}
}

// Outside the model (NewRequest_spec builds only GET and POST): a CONNECT answered 2xx is a tunnel, no
// framing (server.go:1517-1521). Logged only: what a client reads when the handler panics mid-Write.
func TestConnectInfo(t *testing.T) {
	c := tcase{name: "connect-split-panic", method: "CONNECT", handler: func(a *asker, w http.ResponseWriter, req *http.Request) {
		a.write(w, rep('x', 100))
		a.write(w, rep('y', 3000))
		panic("handler bug")
	}}
	o := runCase(t, clients[0], c)
	t.Logf("CONNECT: %s; EOF at an unasked state: %v", o, o.eofUnasked("CONNECT"))
}
