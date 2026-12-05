package streamclose

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// ---------------------------------------------------------------------------------------------
// The programs, each in a child process (an unrecovered panic in any goroutine kills it).

func firstLines(s string, n int) string {
	ls := strings.Split(s, "\n")
	if len(ls) > n {
		ls = ls[:n]
	}
	return strings.Join(ls, "\n")
}

func runChild(t *testing.T, name, env string, main func(), want string) string {
	if os.Getenv(env) == "1" {
		main()
		return ""
	}
	cmd := exec.Command(os.Args[0], "-test.run=^"+name+"$")
	cmd.Env = append(os.Environ(), env+"=1")
	out, err := cmd.CombinedOutput()
	t.Logf("child: %v\n%s", err, firstLines(string(out), 12))
	if err == nil || !strings.Contains(string(out), want) {
		t.Fatalf("Main did not panic as expected:\n%s", out)
	}
	return string(out)
}

// TestMainWriteTo: panics in the body's WriteTo, on the transport's writeLoop goroutine.
func TestMainWriteTo(t *testing.T) {
	out := runChild(t, "TestMainWriteTo", "SC_WRITETO", MainWriteTo,
		"streamclose: the request body's WriteTo")
	if out != "" && !strings.Contains(out, "net/http.(*persistConn).writeLoop") {
		t.Fatalf("not on writeLoop:\n%s", out)
	}
}

// TestMainWriteToCloser: the same through readTrackingBody (an io.ReadCloser body).
func TestMainWriteToCloser(t *testing.T) {
	out := runChild(t, "TestMainWriteToCloser", "SC_WRITETOCLOSER", MainWriteToCloser,
		"streamclose: the request body's WriteTo")
	if out != "" && !strings.Contains(out, "net/http.(*persistConn).writeLoop") {
		t.Fatalf("not on writeLoop:\n%s", out)
	}
}

// TestMainWriteToBytes: the server's handler reads "evil" and panics.
func TestMainWriteToBytes(t *testing.T) {
	runChild(t, "TestMainWriteToBytes", "SC_WRITETOBYTES", MainWriteToBytes,
		"streamclose: the server read evil, not a prefix of abc")
}

// TestMainReadErr: RoundTrip's error is the body's; its Error() panics in the caller.
func TestMainReadErr(t *testing.T) {
	out := runChild(t, "TestMainReadErr", "SC_READERR", MainReadErr,
		"streamclose: the body error's Error")
	if out != "" && !strings.Contains(out, "streamclose.MainReadErr(") {
		t.Fatalf("not in the caller:\n%s", out)
	}
}

// ---------------------------------------------------------------------------------------------
// Measurements, in process.

func listen(t *testing.T, h http.Handler, h2c bool) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	srv := &http.Server{Handler: h}
	if h2c {
		srv.Protocols = new(http.Protocols)
		srv.Protocols.SetUnencryptedHTTP2(true)
	}
	go srv.Serve(l)
	t.Cleanup(func() { srv.Close() })
	return l.Addr().String()
}

func transport(h2c bool) *http.Transport {
	tr := &http.Transport{}
	if h2c {
		tr.Protocols = new(http.Protocols)
		tr.Protocols.SetUnencryptedHTTP2(true)
	}
	return tr
}

func gid() string {
	var b [64]byte
	s := string(b[:runtime.Stack(b[:], false)])
	return strings.Fields(s)[1]
}

func chainTypes(err error) string {
	var ts []string
	for e := err; e != nil; e = errors.Unwrap(e) {
		ts = append(ts, fmt.Sprintf("%T", e))
	}
	return strings.Join(ts, " > ")
}

func safeError(err error) (s string, panicked bool) {
	defer func() {
		if recover() != nil {
			panicked = true
		}
	}()
	return err.Error(), false
}

// TestReadErrNoCall: with a body whose Read fails with badErr, no goroutine of net/http calls its
// Error() (the test process survives; fmt.Errorf inside net/http would recover such a panic anyway),
// and RoundTrip returns the body's error itself, HTTP/1.1 and HTTP/2 (h2c), whose Error() panics;
// Do returns a *url.Error over it, whose Error() returns (url.Error.Error formats with fmt, which
// recovers the inner panic: "%!s(PANIC=Error method: ...)").
func TestReadErrNoCall(t *testing.T) {
	for _, h2c := range []bool{false, true} {
		addr := listen(t, drain{}, h2c)
		for i := 0; i < 10; i++ {
			req, _ := http.NewRequest("POST", "http://"+addr+"/x", errReader{})
			_, err := transport(h2c).RoundTrip(req)
			_, isBad := err.(badErr)
			_, p := safeError(err)
			req2, _ := http.NewRequest("POST", "http://"+addr+"/x", errReader{})
			_, err2 := (&http.Client{Transport: transport(h2c)}).Do(req2)
			_, p2 := safeError(err2)
			if i == 0 {
				t.Logf("h2c=%v RoundTrip err [%s] is badErr=%v Error() panics=%v; Do err [%s] Error() panics=%v",
					h2c, chainTypes(err), isBad, p, chainTypes(err2), p2)
			}
			if !isBad || !p || p2 {
				t.Fatalf("h2c=%v run %d: isBad=%v p=%v p2=%v", h2c, i, isBad, p, p2)
			}
		}
		time.Sleep(200 * time.Millisecond) // let the transports' goroutines run
	}
}

// closeErrBody: reads "abc" then io.EOF; Close returns badErr.
type closeErrBody struct{ abcReader }

func (*closeErrBody) Close() error { return badErr{} }

// TestCloseErr: a body whose Close fails with badErr. What RoundTrip returns, and whether its
// Error() panics (no goroutine of net/http calls it: the process survives).
func TestCloseErr(t *testing.T) {
	for _, h2c := range []bool{false, true} {
		addr := listen(t, drain{}, h2c)
		counts := map[string]int{}
		for i := 0; i < 50; i++ {
			req, _ := http.NewRequest("POST", "http://"+addr+"/x", &closeErrBody{})
			resp, err := transport(h2c).RoundTrip(req)
			k := "ok"
			if err != nil {
				_, p := safeError(err)
				k = fmt.Sprintf("err [%s] Error() panics=%v", chainTypes(err), p)
			} else {
				resp.Body.Close()
			}
			counts[k]++
		}
		t.Logf("h2c=%v: %v", h2c, counts)
		time.Sleep(200 * time.Millisecond)
	}
}

// blockBody: Read yields "abc" once, then blocks until Close; records the order of events and
// the goroutines.
type blockBody struct {
	mu              sync.Mutex
	sent            bool
	closed          chan struct{}
	inRead          atomic.Int32
	closes          atomic.Int32
	closeGids       []string
	closeDuringRead atomic.Bool
}

func newBlockBody() *blockBody { return &blockBody{closed: make(chan struct{})} }

func (b *blockBody) Read(p []byte) (int, error) {
	b.mu.Lock()
	if !b.sent {
		b.sent = true
		b.mu.Unlock()
		return copy(p, "abc"), nil
	}
	b.mu.Unlock()
	b.inRead.Add(1)
	defer b.inRead.Add(-1)
	<-b.closed
	return 0, io.ErrClosedPipe
}

func (b *blockBody) Close() error {
	if b.inRead.Load() > 0 {
		b.closeDuringRead.Store(true)
	}
	b.mu.Lock()
	b.closeGids = append(b.closeGids, gid())
	b.mu.Unlock()
	if b.closes.Add(1) == 1 {
		close(b.closed)
	}
	return nil
}

// answerNow: answers 200 without reading the body ("Connection: close", so that HTTP/1.1's server
// does not first drain the body, which blocks).
type answerNow struct{}

func (answerNow) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	w.Header().Set("Connection", "close")
	w.WriteHeader(200)
	io.WriteString(w, "done")
}

// TestCloseConcurrent: the server answers without reading the body, whose Read blocks. When is the
// body closed, on which goroutine, during a Read, after RoundTrip returned?
func TestCloseConcurrent(t *testing.T) {
	for _, h2c := range []bool{false, true} {
		addr := listen(t, answerNow{}, h2c)
		b := newBlockBody()
		req, _ := http.NewRequest("POST", "http://"+addr+"/x", b)
		caller := gid()
		var resp *http.Response
		var err error
		done := make(chan struct{})
		go func() { resp, err = transport(h2c).RoundTrip(req); close(done) }()
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Logf("h2c=%v: RoundTrip blocked 5s; closes %d", h2c, b.closes.Load())
			b.Close()
			<-done
		}
		closesAtReturn := b.closes.Load()
		if err == nil {
			io.ReadAll(resp.Body)
			resp.Body.Close()
		}
		deadline := time.Now().Add(3 * time.Second)
		for b.closes.Load() == 0 && time.Now().Before(deadline) {
			time.Sleep(10 * time.Millisecond)
		}
		b.mu.Lock()
		t.Logf("h2c=%v: err=%v; closes at RoundTrip's return %d, after %d; Close during a blocked Read=%v; caller goroutine %s, Close goroutines %v",
			h2c, err, closesAtReturn, b.closes.Load(), b.closeDuringRead.Load(), caller, b.closeGids)
		b.mu.Unlock()
		if b.closes.Load() == 0 {
			b.Close() // unblock
		}
	}
}

// countCloser: reads "abc" then io.EOF; counts Close calls.
type countCloser struct {
	abcReader
	n atomic.Int32
}

func (c *countCloser) Close() error { c.n.Add(1); return nil }

// TestCloseTwice: Client.Do on a 303: how often is the body closed?
func TestCloseTwice(t *testing.T) {
	for _, code := range []int{301, 302, 303, 307} {
		addr := listen(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			io.ReadAll(r.Body)
			if r.URL.Path == "/x" {
				w.Header().Set("Location", "/y")
				w.WriteHeader(code)
				return
			}
			w.WriteHeader(200)
		}), false)
		c := &countCloser{}
		req, _ := http.NewRequest("POST", "http://"+addr+"/x", c)
		resp, err := (&http.Client{Transport: &http.Transport{}}).Do(req)
		st := 0
		if err == nil {
			st = resp.StatusCode
			resp.Body.Close()
		}
		time.Sleep(100 * time.Millisecond)
		t.Logf("%d: final status %d err %v; body closed %d times", code, st, err, c.n.Load())
	}
}

// TestInMemoryStream: a *bytes.Reader given as the "stream" (streamHas does not exclude it):
// NewRequest sets ContentLength and GetBody; the transport uses its WriteTo (the real one).
func TestInMemoryStream(t *testing.T) {
	addr := listen(t, prefixCheck{make(chan string, 1)}, false)
	req, _ := http.NewRequest("POST", "http://"+addr+"/x", bytes.NewReader([]byte("abc")))
	resp, err := (&http.Transport{}).RoundTrip(req)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	t.Logf("ContentLength %d GetBody!=nil %v status %d", req.ContentLength, req.GetBody != nil, resp.StatusCode)
}

// isPanicErr: an error whose Error returns, and whose Is panics.
type isPanicErr struct{}

func (isPanicErr) Error() string   { return "isPanicErr" }
func (isPanicErr) Is(e error) bool { panic("streamclose: the Close error's Is") }

// closeIsBody: reads "abc" then io.EOF; Close returns isPanicErr.
type closeIsBody struct{ abcReader }

func (*closeIsBody) Close() error { return isPanicErr{} }

// TestCloseErrIs: over HTTP/1.1 a Close error is in RoundTrip's error tree (fmt.Errorf's %w), so
// errors.Is on RoundTrip's error calls its Is (errStrOk's errTreeOk is about the whole tree).
func TestCloseErrIs(t *testing.T) {
	addr := listen(t, drain{}, false)
	counts := map[string]int{}
	for i := 0; i < 20; i++ {
		req, _ := http.NewRequest("POST", "http://"+addr+"/x", &closeIsBody{})
		resp, err := (&http.Transport{}).RoundTrip(req)
		if err != nil {
			p := func() (p bool) {
				defer func() { p = recover() != nil }()
				errors.Is(err, io.EOF)
				return
			}()
			counts[fmt.Sprintf("err [%s] errors.Is panics=%v", chainTypes(err), p)]++
		} else {
			resp.Body.Close()
			counts["ok"]++
		}
	}
	t.Logf("%v", counts)
}
