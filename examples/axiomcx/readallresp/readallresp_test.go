// Package readallresp is the Go check of http.ReadAll_resp_spec's prefix conjunct (Proof/net/http/
// Boundary.lean; #85 D1, 2026-12-04; notes/axiom-review/http-readall-prefix.md): what io.ReadAll of a
// response body returns, with or without an error, is a prefix of what the handler wrote (the bytes
// each of its Writes reported written), as respRead_spec and ReadFull_resp_spec state of each read.
//
// A real net/http server and client over loopback, three clients: a plain http.Transport (compression
// on, as Go's default), etcd's transport.NewTimeoutTransport (rafthttp's round trippers; with a read
// timeout for the timeout case) and HTTP/2 over TLS (httptest's EnableHTTP2). Cases: complete bodies
// (Content-Length and chunked), the handler aborting mid-body (panic(http.ErrAbortHandler), with and
// without a Flush), a short or overlong Content-Length, the connection closed mid-body (hijack and
// close; the server closing its connections), large bodies, client timeouts mid-body, a 1xx before the
// response, HEAD and 204, and gzip bytes without Content-Encoding.
//
// TestRawKey* are not checks of the claim: they show the premise gap the review found (respHdrsOk
// tests a raw header-map key against the canonical respNoKeys, so a handler that stores
// "content-encoding" or "transfer-encoding" in its header map directly passes it, and the client then
// reads the decoded body, not a prefix of what the handler wrote; srvView compares raw keys with
// canonical ones, so a raw "x-foo" is invisible to the model and seen by the client). They PASS when Go
// shows the gap. TestCanonFramingKeys checks that canonical Transfer-Encoding/Content-Length values,
// which respHdrsOk admits, keep the prefix (the proposed fix, canonical keys only, rests on it).
//
// TestReadAllEOFWhole (T1 of notes/ttlhttp-plan.md, (B), 2026-12-05) checks the EOF clause proposed for
// respRead_spec: a read that ends in io.EOF (io.ReadAll's nil error) has all the handler's writes
// reported written, but for HEAD (the body dropped; the "head" case). Measured 2026-12-05 on all
// three clients: every case passes; a whole Content-Length body flushed and then a panic is read
// whole without error on HTTP/1 (the model: the handler committed, handlerDone's first arm), a
// chunked one ends in unexpected EOF, HTTP/2 in a stream error.
//
// Run: cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/readallresp/ -v -timeout 300s
package readallresp

import (
	"bytes"
	"compress/gzip"
	"crypto/rand"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"strconv"
	"sync"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
)

// rec records what the handler's writes reported written (p[:n] of each), and when it is done.
type rec struct {
	mu   sync.Mutex
	w    []byte
	done chan struct{}
}

func (r *rec) write(w http.ResponseWriter, p []byte) error {
	n, err := w.Write(p)
	r.mu.Lock()
	r.w = append(r.w, p[:n]...)
	r.mu.Unlock()
	return err
}

func (r *rec) get() []byte {
	r.mu.Lock()
	defer r.mu.Unlock()
	return append([]byte(nil), r.w...)
}

type tcase struct {
	name    string
	method  string
	timeout time.Duration // client timeout (http.Client.Timeout), 0: none
	rdTO    time.Duration // etcd transport's read timeout, 0: none
	h1Only  bool          // uses http.Hijacker (HTTP/1 only)
	handler func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request)
}

func randBytes(n int) []byte {
	b := make([]byte, n)
	rand.Read(b)
	return b
}

func flush(w http.ResponseWriter) { w.(http.Flusher).Flush() }

// waitCtx blocks until the request's context is done (the client went away) or 10 s.
func waitCtx(req *http.Request) {
	select {
	case <-req.Context().Done():
	case <-time.After(10 * time.Second):
	}
}

var big = randBytes(16 << 20)

var cases = []tcase{
	{name: "cl-small", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, []byte("hello, world"))
	}},
	{name: "cl-explicit", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		b := randBytes(100000)
		w.Header().Set("Content-Length", strconv.Itoa(len(b)))
		for i := 0; i < len(b); i += 7000 {
			r.write(w, b[i:min(i+7000, len(b))])
		}
	}},
	{name: "chunked", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		for i := 0; i < 50; i++ {
			r.write(w, randBytes(1000+i))
			flush(w)
		}
	}},
	{name: "chunked-post", method: "POST", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		io.Copy(io.Discard, req.Body)
		r.write(w, []byte("ok"))
		flush(w)
		r.write(w, []byte(" more"))
	}},
	{name: "abort-flush", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(1000))
		flush(w)
		r.write(w, randBytes(500))
		panic(http.ErrAbortHandler)
	}},
	{name: "abort-noflush-small", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(100))
		panic(http.ErrAbortHandler)
	}},
	{name: "abort-noflush-large", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(100000))
		panic(http.ErrAbortHandler)
	}},
	{name: "abort-cl", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "100000")
		r.write(w, randBytes(30000))
		flush(w)
		panic(http.ErrAbortHandler)
	}},
	{name: "cl-short", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "1000")
		r.write(w, randBytes(500))
	}},
	{name: "cl-over", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "10")
		r.write(w, []byte("0123456"))
		// HTTP/1: Write returns 0, ErrContentLength; HTTP/2: 9, nil, and the client reads 10 bytes and an
		// error (both a prefix of what the writes reported).
		n, err := w.Write([]byte("789abcdef"))
		r.mu.Lock()
		r.w = append(r.w, []byte("789abcdef")[:n]...)
		r.mu.Unlock()
		t.Logf("cl-over: the write past the Content-Length: %d, %v", n, err)
	}},
	{name: "hijack-close", h1Only: true, handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(5000))
		flush(w)
		c, _, err := w.(http.Hijacker).Hijack()
		if err != nil {
			t.Errorf("hijack: %v", err)
			return
		}
		c.Close()
	}},
	{name: "hijack-close-cl", h1Only: true, handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "100000")
		r.write(w, randBytes(5000))
		flush(w)
		c, _, err := w.(http.Hijacker).Hijack()
		if err != nil {
			t.Errorf("hijack: %v", err)
			return
		}
		c.Close()
	}},
	{name: "server-closes-conns", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(5000))
		flush(w)
		ts.CloseClientConnections()
		for i := 0; i < 10; i++ {
			if r.write(w, randBytes(5000)) != nil {
				break
			}
			flush(w)
		}
	}},
	{name: "large-cl", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", strconv.Itoa(len(big)))
		r.write(w, big)
	}},
	{name: "large-chunked", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		for i := 0; i < len(big); i += 1 << 20 {
			r.write(w, big[i:i+1<<20])
			flush(w)
		}
	}},
	{name: "client-timeout", timeout: 500 * time.Millisecond, handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(3000))
		flush(w)
		waitCtx(req)
		r.write(w, randBytes(3000))
	}},
	{name: "read-timeout", rdTO: 300 * time.Millisecond, handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(3000))
		flush(w)
		waitCtx(req)
		r.write(w, randBytes(3000))
	}},
	{name: "early-hints", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Link", "</a.css>; rel=preload")
		w.WriteHeader(http.StatusEarlyHints)
		w.WriteHeader(http.StatusOK)
		r.write(w, []byte("after hints"))
	}},
	{name: "head", method: "HEAD", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, []byte("a HEAD body"))
	}},
	{name: "no-content", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.WriteHeader(http.StatusNoContent)
		r.write(w, []byte("not allowed"))
	}},
	{name: "gzip-bytes-plain", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, gz([]byte("hello")))
	}},
}

func gz(b []byte) []byte {
	var G bytes.Buffer
	zw := gzip.NewWriter(&G)
	zw.Write(b)
	zw.Close()
	return G.Bytes()
}

type client struct {
	name string
	h2   bool
	mk   func(ts *httptest.Server, c tcase) (*http.Client, error)
}

var clients = []client{
	{name: "h1", mk: func(ts *httptest.Server, c tcase) (*http.Client, error) {
		return &http.Client{Transport: &http.Transport{}, Timeout: c.timeout}, nil
	}},
	{name: "etcd", mk: func(ts *httptest.Server, c tcase) (*http.Client, error) {
		rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, c.rdTO, c.rdTO)
		return &http.Client{Transport: rt, Timeout: c.timeout}, err
	}},
	{name: "h2", h2: true, mk: func(ts *httptest.Server, c tcase) (*http.Client, error) {
		cl := ts.Client()
		cl.Timeout = c.timeout
		return cl, nil
	}},
}

func TestReadAllPrefix(t *testing.T) {
	for _, cl := range clients {
		for _, c := range cases {
			if c.h1Only && cl.h2 || c.rdTO != 0 && cl.name != "etcd" {
				continue
			}
			t.Run(cl.name+"/"+c.name, func(t *testing.T) { run(t, cl, c, true) })
		}
	}
}

// run serves c.handler, sends one request, reads the body with io.ReadAll and checks the prefix.
// It returns what was read and what the handler wrote.
func run(t *testing.T, cl client, c tcase, check bool) ([]byte, []byte) {
	got, w, _ := runE(t, cl, c, check)
	return got, w
}

// runE is run that also returns io.ReadAll's error (errNoResponse when Do failed).
func runE(t *testing.T, cl client, c tcase, check bool) ([]byte, []byte, error) {
	r := &rec{done: make(chan struct{})}
	var ts *httptest.Server
	ts = httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		defer close(r.done)
		c.handler(t, ts, r, w, req)
	}))
	if cl.h2 {
		ts.EnableHTTP2 = true
		ts.StartTLS()
	} else {
		ts.Start()
	}
	defer ts.Close()
	hc, err := cl.mk(ts, c)
	if err != nil {
		t.Fatal(err)
	}
	m := c.method
	if m == "" {
		m = "GET"
	}
	var body io.Reader
	if m == "POST" {
		body = bytes.NewBufferString("request body")
	}
	req, _ := http.NewRequest(m, ts.URL+"/x", body)
	resp, err := hc.Do(req)
	if err != nil {
		t.Logf("%s: no response: %v", c.name, err)
		waitDone(t, r)
		return nil, r.get(), errNoResponse
	}
	got, rerr := io.ReadAll(resp.Body)
	resp.Body.Close()
	if cl.h2 != (resp.ProtoMajor == 2) {
		t.Errorf("protocol %s", resp.Proto)
	}
	waitDone(t, r)
	w := r.get()
	t.Logf("%s: status %d, read %d bytes, err %v; handler wrote %d bytes", c.name, resp.StatusCode, len(got), rerr, len(w))
	if check && !bytes.HasPrefix(w, got) {
		t.Errorf("%s: read %d bytes, not a prefix of the %d the handler wrote (err %v)", c.name, len(got), len(w), rerr)
	}
	return got, w, rerr
}

var errNoResponse = errors.New("no response")

// eofCases are cases beyond cases for TestReadAllEOFWhole: a handler that commits a whole
// Content-Length body (flushed) and then panics, with Go's abort value and with another one.
var eofCases = []tcase{
	{name: "cl-complete-abort", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "1000")
		r.write(w, randBytes(1000))
		flush(w)
		panic(http.ErrAbortHandler)
	}},
	{name: "cl-complete-panic", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Length", "1000")
		r.write(w, randBytes(1000))
		flush(w)
		panic("handler bug")
	}},
	{name: "chunked-complete-panic", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		r.write(w, randBytes(1000))
		flush(w)
		panic("handler bug")
	}},
}

// TestReadAllEOFWhole is the Go check of the EOF clause proposed for http.respRead_spec (T1 of
// notes/ttlhttp-plan.md, (B)): when io.ReadAll of a response body returns no error (the body's
// Read returned io.EOF), the bytes are all that the handler's writes reported written, for every
// method but HEAD (Go's server drops a HEAD response's body while its Writes report it written:
// the "head" case shows the exception, which the clause excludes).
func TestReadAllEOFWhole(t *testing.T) {
	for _, cl := range clients {
		for _, c := range append(append([]tcase(nil), cases...), eofCases...) {
			if c.h1Only && cl.h2 || c.rdTO != 0 && cl.name != "etcd" {
				continue
			}
			t.Run(cl.name+"/"+c.name, func(t *testing.T) {
				got, w, rerr := runE(t, cl, c, false)
				if rerr != nil {
					return
				}
				whole := bytes.Equal(got, w)
				if c.method == "HEAD" {
					if whole {
						t.Errorf("%s: expected the HEAD exception (body dropped), read %d of %d", c.name, len(got), len(w))
					}
					return
				}
				if !whole {
					t.Errorf("%s: io.ReadAll returned nil with %d bytes, the handler wrote %d", c.name, len(got), len(w))
				}
			})
		}
	}
}

func waitDone(t *testing.T, r *rec) {
	select {
	case <-r.done:
	case <-time.After(20 * time.Second):
		t.Fatalf("handler not done")
	}
}

// The premise gap: a raw "content-encoding" key in the handler's header map. Go's server writes the
// key as stored (Header.writeSubset), the client canonicalizes it (textproto), and the Transport,
// having added Accept-Encoding: gzip itself, decompresses: the body read is "hello", which is not a
// prefix of the gzip bytes the handler wrote. respHdrsOk (p.1 ∉ respNoKeys, p.1 the raw key) admits it.
func TestRawKeyContentEncoding(t *testing.T) {
	g := gz([]byte("hello"))
	for _, cl := range clients[:2] {
		c := tcase{name: "raw-content-encoding", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
			w.Header()["content-encoding"] = []string{"gzip"}
			r.write(w, g)
		}}
		got, w := run(t, cl, c, false)
		t.Logf("%s: read %q; handler wrote % x", cl.name, got, w)
		if string(got) != "hello" || bytes.HasPrefix(w, got) {
			t.Errorf("%s: no gap: read %q", cl.name, got)
		}
	}
}

// The same with the canonical key, for comparison (excluded by respHdrsOk; examples/premisefix/httpgzip).
func TestCanonKeyContentEncoding(t *testing.T) {
	g := gz([]byte("hello"))
	c := tcase{name: "canon-content-encoding", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header().Set("Content-Encoding", "gzip")
		r.write(w, g)
	}}
	got, _ := run(t, clients[0], c, false)
	if string(got) != "hello" {
		t.Errorf("read %q", got)
	}
}

// A raw "transfer-encoding: chunked" key: Go's server does not see it (its lookups are canonical), frames
// the body with its own Content-Length, and writes the raw key too; Go's client then decodes the body as
// chunked. The handler writes a chunked encoding of "hello"; the client reads "hello".
func TestRawKeyTransferEncoding(t *testing.T) {
	c := tcase{name: "raw-transfer-encoding", handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
		w.Header()["transfer-encoding"] = []string{"chunked"}
		r.write(w, []byte("5\r\nhello\r\n0\r\n\r\n"))
	}}
	got, w := run(t, clients[0], c, false)
	t.Logf("read %q; handler wrote %q", got, w)
	if bytes.HasPrefix(w, got) {
		t.Logf("no gap with transfer-encoding (read is a prefix)")
	}
}

// Canonical Transfer-Encoding and Content-Length values a handler may set (respHdrsOk admits them: only
// respNoKeys are excluded): Go's server sees them (canonical lookups) and frames the body itself, so the
// prefix holds (or no response). A proposed fix of the raw-key gap (every key canonical) rests on this.
func TestCanonFramingKeys(t *testing.T) {
	for _, kv := range [][2]string{{"Transfer-Encoding", "chunked"}, {"Transfer-Encoding", "identity"},
		{"Transfer-Encoding", "gzip"}, {"Transfer-Encoding", "gzip, chunked"}, {"Transfer-Encoding", "5"},
		{"Content-Length", "3"}, {"Content-Length", "7"}, {"Content-Length", "x"}} {
		for _, cl := range clients {
			c := tcase{name: kv[0] + ": " + kv[1], handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
				w.Header().Set(kv[0], kv[1])
				r.write(w, []byte("5\r\nhello\r\n0\r\n\r\n"))
			}}
			run(t, cl, c, true)
		}
	}
}

// Raw (non-canonical) framing keys other than transfer-encoding: what the client reads.
func TestRawKeyOthers(t *testing.T) {
	for _, kv := range [][2]string{{"content-length", "3"}, {"content-length", "15"}, {"content-length", "40"}, {"transfer-encoding", "identity"}} {
		c := tcase{name: "raw " + kv[0] + ": " + kv[1], handler: func(t *testing.T, ts *httptest.Server, r *rec, w http.ResponseWriter, req *http.Request) {
			w.Header()[kv[0]] = []string{kv[1]}
			r.write(w, []byte("5\r\nhello\r\n0\r\n\r\n"))
		}}
		got, w := run(t, clients[0], c, false)
		t.Logf("%s: read %q, prefix %v", c.name, got, bytes.HasPrefix(w, got))
	}
}

// The same gap in the client's view of the headers (srvView, roundTripperOk's post): a raw "x-foo" key in
// the handler's map has no value at canonKey "X-Foo" in the model's list (hdrGet compares the stored key
// with the canonical one), but the client reads it there.
func TestRawKeyView(t *testing.T) {
	r := &rec{done: make(chan struct{})}
	ts := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		defer close(r.done)
		w.Header()["x-foo"] = []string{"v"}
		r.write(w, []byte("ok"))
	}))
	defer ts.Close()
	resp, err := http.Get(ts.URL)
	if err != nil {
		t.Fatal(err)
	}
	io.ReadAll(resp.Body)
	resp.Body.Close()
	waitDone(t, r)
	t.Logf(`client: Header.Get("X-Foo") = %q`, resp.Header.Get("X-Foo"))
	if resp.Header.Get("X-Foo") != "v" {
		t.Errorf("no gap")
	}
}
