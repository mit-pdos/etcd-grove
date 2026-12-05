package bodyreadfail

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"strings"
	"testing"
	"time"
)

// One Read's result.
type step struct {
	n   int
	err error
}

func (s step) String() string { return fmt.Sprintf("(%d, %v)", s.n, s.err) }

// What a handler saw.
type rec struct {
	reads    []step // until the first error, then `extra` more
	data     []byte // the bytes read
	closeErr error
	closeMsg string // closeErr.Error(), called in the handler
	panicked any
	note     string
}

// firstErr is the index of the first Read that returned an error (-1 if none).
func (r rec) firstErr() int {
	for i, s := range r.reads {
		if s.err != nil {
			return i
		}
	}
	return -1
}

// after lists the Reads after the first error.
func (r rec) after() []step {
	i := r.firstErr()
	if i < 0 {
		return nil
	}
	return r.reads[i+1:]
}

func (r rec) String() string {
	return fmt.Sprintf("read %d bytes; reads %v; Close=%v; %s", len(r.data), r.reads, r.closeErr, r.note)
}

// readLoop reads rd with a 64-byte buffer until its first error, then extra more times.
func readLoop(o *rec, rd io.Reader, extra int) {
	buf := make([]byte, 64)
	for i := 0; i < 1<<16; i++ {
		n, err := rd.Read(buf)
		o.reads = append(o.reads, step{n, err})
		o.data = append(o.data, buf[:n]...)
		if err != nil {
			break
		}
	}
	for i := 0; i < extra; i++ {
		n, err := rd.Read(buf)
		o.reads = append(o.reads, step{n, err})
		o.data = append(o.data, buf[:n]...)
	}
}

func doClose(o *rec, c io.Closer) {
	o.closeErr = c.Close()
	if o.closeErr != nil {
		o.closeMsg = o.closeErr.Error()
	}
}

// probe: pre (if any), then r.Body read until its first error and extra more times, then Close.
func probe(got chan<- rec, extra int, pre func(w http.ResponseWriter, r *http.Request, o *rec)) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o rec
		defer func() {
			o.panicked = recover()
			got <- o
		}()
		if pre != nil {
			pre(w, r, &o)
		}
		readLoop(&o, r.Body, extra)
		doClose(&o, r.Body)
	})
}

// serve runs an HTTP/1 (and h2c, if h2c) server for h.
func serve(t *testing.T, h http.Handler, h2c bool) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	srv := &http.Server{Handler: h, ErrorLog: nil}
	if h2c {
		var p http.Protocols
		p.SetHTTP1(true)
		p.SetUnencryptedHTTP2(true)
		srv.Protocols = &p
	}
	t.Cleanup(func() { srv.Close() })
	go srv.Serve(l)
	return l.Addr().String()
}

func dial(t *testing.T, a string) *net.TCPConn {
	t.Helper()
	c, err := net.Dial("tcp", a)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	return c.(*net.TCPConn)
}

func wait(t *testing.T, got <-chan rec) rec {
	t.Helper()
	select {
	case o := <-got:
		if o.panicked != nil {
			t.Fatalf("handler panicked: %v", o.panicked)
		}
		if o.closeErr != nil && o.closeMsg == "" {
			t.Fatalf("Close's error has an empty Error(): %#v", o.closeErr)
		}
		return o
	case <-time.After(10 * time.Second):
		t.Fatal("handler did not return")
		return rec{}
	}
}

func pattern(n int) []byte {
	b := make([]byte, n)
	for i := range b {
		b[i] = byte(i*7 + i/251)
	}
	return b
}

func post(c net.Conn, hdr string, body []byte) {
	fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\n%s\r\n", hdr)
	c.Write(body)
}

// allErr checks every step of ss returned 0 bytes and an error satisfying ok.
func allErr(t *testing.T, what string, ss []step, ok func(error) bool) {
	t.Helper()
	if len(ss) == 0 {
		t.Fatalf("%s: no Read after the first error", what)
	}
	for _, s := range ss {
		if s.n != 0 || !ok(s.err) {
			t.Fatalf("%s: a Read after the error returned %v", what, s)
		}
	}
}

func is(e error) func(error) bool { return func(err error) bool { return err == e } }

// ---- The finding behind bodyFailed (copy of examples/premisefix/readallclose's test) ----

// hashKVLike is etcd's hashKVHandler pattern (defer r.Body.Close(), then io.ReadAll(r.Body)), with
// one more Read after a failed ReadAll.
type obs struct {
	b        []byte
	err      error
	closeErr error
	closeMsg string
	panicked any
	extraN   int
	extraErr error
}

func hashKVLike(got chan<- obs) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o obs
		defer func() {
			o.panicked = recover()
			got <- o
		}()
		defer func() {
			o.closeErr = r.Body.Close()
			if o.closeErr != nil {
				o.closeMsg = o.closeErr.Error()
			}
		}()
		o.b, o.err = io.ReadAll(r.Body)
		if o.err != nil {
			o.extraN, o.extraErr = r.Body.Read(make([]byte, 64))
			http.Error(w, "error reading body", http.StatusBadRequest)
			return
		}
		w.Write([]byte("ok"))
	})
}

// TestReadAfterUnexpectedEOF: after io.ErrUnexpectedEOF, the body's next Read returns (0, io.EOF),
// short of the request's declared bytes (go1.27.3 net/http/transfer.go:861-885: sawEOF is set
// before the error is replaced). What the previous bodyRead_spec denied (its state after any error
// was bodyReader, whose Read returns EOF only at the end of R.body).
func TestReadAfterUnexpectedEOF(t *testing.T) {
	got := make(chan obs, 1)
	a := serve(t, hashKVLike(got), false)
	c := dial(t, a)
	post(c, "Content-Length: 1000\r\n", pattern(10))
	c.CloseWrite()
	var o obs
	select {
	case o = <-got:
	case <-time.After(10 * time.Second):
		t.Fatal("handler did not return")
	}
	if o.panicked != nil {
		t.Fatalf("panicked: %v", o.panicked)
	}
	t.Logf("ReadAll %d of 1000 bytes, err=%v; then Read = (%d, %v); Close=%v",
		len(o.b), o.err, o.extraN, o.extraErr, o.closeErr)
	if o.err != io.ErrUnexpectedEOF || o.extraN != 0 || o.extraErr != io.EOF || len(o.b) != 10 {
		t.Fatalf("expected ErrUnexpectedEOF after 10 bytes, then (0, io.EOF)")
	}
	if o.closeErr != nil && o.closeMsg == "" {
		t.Fatalf("Close's error has an empty Error()")
	}
}

// ---- HTTP/1, Content-Length ----

// Exact: EOF exactly at the end of the body, and again after it; Close nil.
func TestCLExact(t *testing.T) {
	for _, n := range []int{1, 64, 1000} {
		got := make(chan rec, 1)
		a := serve(t, probe(got, 2, nil), false)
		c := dial(t, a)
		sent := pattern(n)
		post(c, fmt.Sprintf("Content-Length: %d\r\n", n), sent)
		o := wait(t, got)
		t.Logf("n=%d: %v", n, o)
		if !bytes.Equal(o.data, sent) || o.reads[o.firstErr()].err != io.EOF {
			t.Fatalf("n=%d: not EOF at the full body", n)
		}
		allErr(t, "exact", o.after(), is(io.EOF))
		if o.closeErr != nil {
			t.Fatalf("Close after EOF: %v", o.closeErr)
		}
	}
}

// Short (the connection ends before Content-Length): ErrUnexpectedEOF, then (0, EOF) short of
// the body (no Read before the failed one returned EOF); Close after it returns nil.
func TestCLShort(t *testing.T) {
	got := make(chan rec, 1)
	a := serve(t, probe(got, 3, nil), false)
	c := dial(t, a)
	sent := pattern(10)
	post(c, "Content-Length: 1000\r\n", sent)
	c.CloseWrite()
	o := wait(t, got)
	t.Logf("%v", o)
	i := o.firstErr()
	if o.reads[i].err != io.ErrUnexpectedEOF || !bytes.Equal(o.data, sent) {
		t.Fatalf("expected ErrUnexpectedEOF after the 10 bytes")
	}
	for _, s := range o.reads[:i] {
		if s.err != nil {
			t.Fatalf("an error before the failed Read")
		}
	}
	allErr(t, "short", o.after(), is(io.EOF))
	if o.closeErr != nil {
		t.Fatalf("Close after ErrUnexpectedEOF: %v", o.closeErr)
	}
}

// Early close: the handler closes after 5 of 100 bytes; every later Read fails with
// ErrBodyReadAfterClose (never EOF).
func TestCLEarlyClose(t *testing.T) {
	got := make(chan rec, 1)
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o rec
		defer func() { o.panicked = recover(); got <- o }()
		p := make([]byte, 5)
		_, err := io.ReadFull(r.Body, p)
		o.note = fmt.Sprintf("ReadFull 5: %v", err)
		doClose(&o, r.Body)
		readLoop(&o, r.Body, 2)
	}), false)
	c := dial(t, a)
	post(c, "Content-Length: 100\r\n", pattern(100))
	o := wait(t, got)
	t.Logf("%v", o)
	allErr(t, "after Close", o.reads, is(http.ErrBodyReadAfterClose))
}

// ---- HTTP/1: the response header written before the body is read ----

func flushFirst(size int) func(http.ResponseWriter, *http.Request, *rec) {
	return func(w http.ResponseWriter, r *http.Request, o *rec) {
		w.Write(bytes.Repeat([]byte("z"), size))
		w.(http.Flusher).Flush()
	}
}

// Small body (under 256 KiB unread): writeHeader closes the body (server.go:1456-1476, the
// discard), so the handler's later Reads fail with ErrBodyReadAfterClose: no EOF short of the
// body, no bytes skipped.
func TestHeaderFirstSmall(t *testing.T) {
	for _, size := range []int{1, 4096} {
		got := make(chan rec, 1)
		a := serve(t, probe(got, 2, flushFirst(size)), false)
		c := dial(t, a)
		post(c, "Content-Length: 10\r\n", pattern(10))
		o := wait(t, got)
		t.Logf("response %d bytes before reading: %v", size, o)
		allErr(t, "header first", o.reads, is(http.ErrBodyReadAfterClose))
	}
}

// Large body (256 KiB or more unread): the body is left alone (tooBig): the handler reads all of
// it, EOF exactly at its end.
func TestHeaderFirstLarge(t *testing.T) {
	got := make(chan rec, 1)
	a := serve(t, probe(got, 1, flushFirst(4096)), false)
	c := dial(t, a)
	sent := pattern(300 << 10)
	fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nContent-Length: %d\r\n\r\n", len(sent))
	go c.Write(sent)
	o := wait(t, got)
	t.Logf("read %d of %d; first error %v; after %v", len(o.data), len(sent), o.reads[o.firstErr()], o.after())
	if !bytes.Equal(o.data, sent) || o.reads[o.firstErr()].err != io.EOF {
		t.Fatalf("not the whole body then EOF")
	}
	allErr(t, "large", o.after(), is(io.EOF))
}

// Chunked, header first: the discard closes the body (a small one read to its end, a large one
// after 256 KiB + 1): ErrBodyReadAfterClose.
func TestHeaderFirstChunked(t *testing.T) {
	for _, big := range []bool{false, true} {
		got := make(chan rec, 1)
		a := serve(t, probe(got, 1, flushFirst(4096)), false)
		c := dial(t, a)
		fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n")
		if !big {
			fmt.Fprintf(c, "5\r\nhello\r\n0\r\n\r\n")
		} else {
			go func() {
				chunk := pattern(4096)
				for i := 0; i < 100; i++ { // 400 KiB
					if _, err := fmt.Fprintf(c, "1000\r\n%s\r\n", chunk); err != nil {
						return
					}
				}
				fmt.Fprintf(c, "0\r\n\r\n")
			}()
		}
		o := wait(t, got)
		t.Logf("big=%v: %v", big, o)
		allErr(t, "chunked header first", o.reads, is(http.ErrBodyReadAfterClose))
	}
}

// ---- HTTP/1, chunked ----

func chunked(t *testing.T, wire string, half bool, extra int) rec {
	t.Helper()
	got := make(chan rec, 1)
	a := serve(t, probe(got, extra, nil), false)
	c := dial(t, a)
	fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n%s", wire)
	if half {
		c.CloseWrite()
	}
	return wait(t, got)
}

// Valid: EOF exactly after the stream's bytes, and again.
func TestChunkedValid(t *testing.T) {
	o := chunked(t, "5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n", false, 2)
	t.Logf("%v", o)
	if string(o.data) != "hello world" || o.reads[o.firstErr()].err != io.EOF {
		t.Fatalf("not EOF at the stream's end")
	}
	allErr(t, "valid", o.after(), is(io.EOF))
}

// Truncated (mid-chunk, or between chunks): ErrUnexpectedEOF, sticky (chunkedReader.err): never
// EOF afterwards. What bodyStreamRead_spec's state after an error needs.
func TestChunkedTruncated(t *testing.T) {
	for _, wire := range []string{"5\r\nhel", "5\r\nhello\r\n", "5\r\nhello\r\n6\r"} {
		o := chunked(t, wire, true, 3)
		t.Logf("%q: %v", wire, o)
		if o.reads[o.firstErr()].err != io.ErrUnexpectedEOF {
			t.Fatalf("%q: expected ErrUnexpectedEOF", wire)
		}
		allErr(t, "truncated", o.after(), is(io.ErrUnexpectedEOF))
		if o.closeErr == nil {
			t.Logf("%q: Close nil", wire)
		}
	}
}

// Malformed chunk framing: the error is sticky.
func TestChunkedMalformed(t *testing.T) {
	o := chunked(t, "5\r\nhelloXX6\r\n world\r\n0\r\n\r\n", false, 3)
	t.Logf("%v", o)
	first := o.reads[o.firstErr()].err
	if first == io.EOF {
		t.Fatalf("EOF on a malformed stream")
	}
	allErr(t, "malformed", o.after(), is(first))
}

// A bad trailer: the Read that reaches the end returns the trailer's error and closes the body
// (transfer.go:867-877): later Reads fail with ErrBodyReadAfterClose, never EOF; Close nil.
func TestChunkedBadTrailer(t *testing.T) {
	for _, wire := range []string{"5\r\nhello\r\n0\r\nX", "5\r\nhello\r\n0\r\nbad trailer\r\n\r\n"} {
		o := chunked(t, wire, true, 2)
		t.Logf("%q: %v", wire, o)
		first := o.reads[o.firstErr()].err
		if first == io.EOF || first == nil {
			t.Fatalf("%q: EOF with a bad trailer", wire)
		}
		allErr(t, "bad trailer", o.after(), is(http.ErrBodyReadAfterClose))
		if o.closeErr != nil {
			t.Fatalf("Close: %v", o.closeErr)
		}
	}
}

// ---- Expect: 100-continue ----

func readContinue(t *testing.T, br *bufio.Reader) {
	t.Helper()
	line, err := br.ReadString('\n')
	if err != nil || !strings.HasPrefix(line, "HTTP/1.1 100") {
		t.Fatalf("expected 100 Continue, got %q %v", line, err)
	}
	br.ReadString('\n') // the blank line
}

// The body after the 100: full (EOF at the end) or short (ErrUnexpectedEOF, then (0, EOF): the
// same as without Expect, through expectContinueReader).
func TestExpectContinue(t *testing.T) {
	for _, short := range []bool{false, true} {
		got := make(chan rec, 1)
		a := serve(t, probe(got, 2, nil), false)
		c := dial(t, a)
		br := bufio.NewReader(c)
		fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 100\r\n\r\n")
		readContinue(t, br)
		if short {
			c.Write(pattern(10))
			c.CloseWrite()
		} else {
			c.Write(pattern(100))
		}
		o := wait(t, got)
		t.Logf("short=%v: %v", short, o)
		first := o.reads[o.firstErr()].err
		if !short && (first != io.EOF || len(o.data) != 100) {
			t.Fatalf("not EOF at the end")
		}
		if short && (first != io.ErrUnexpectedEOF || len(o.data) != 10) {
			t.Fatalf("not ErrUnexpectedEOF")
		}
		allErr(t, "expect", o.after(), is(io.EOF))
	}
}

// The response header first, under Expect: no 100 is sent, the connection is to close; the client
// (as Go's does on a final response) sends no body and closes: ErrUnexpectedEOF after 0 bytes.
func TestExpectHeaderFirst(t *testing.T) {
	got := make(chan rec, 1)
	a := serve(t, probe(got, 2, flushFirst(10)), false)
	c := dial(t, a)
	br := bufio.NewReader(c)
	fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nExpect: 100-continue\r\nContent-Length: 100\r\n\r\n")
	resp, err := http.ReadResponse(br, nil)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("client: status %d", resp.StatusCode)
	c.CloseWrite()
	o := wait(t, got)
	t.Logf("%v", o)
	if first := o.reads[o.firstErr()].err; first == io.EOF || first == nil {
		t.Fatalf("EOF short of the body: %v", first)
	}
}

// ---- Read deadlines (HTTP/1) ----

// A deadline in the past: the Read fails with a timeout (not EOF), and so does the next; Close then
// returns (an error whose Error() returns, or nil).
func TestDeadlineHTTP1(t *testing.T) {
	got := make(chan rec, 1)
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o rec
		defer func() { o.panicked = recover(); got <- o }()
		p := make([]byte, 5)
		io.ReadFull(r.Body, p)
		o.data = append(o.data, p...)
		if err := http.NewResponseController(w).SetReadDeadline(time.Now().Add(-time.Second)); err != nil {
			o.note = "SetReadDeadline: " + err.Error()
		}
		readLoop(&o, r.Body, 2)
		doClose(&o, r.Body)
	}), false)
	c := dial(t, a)
	post(c, "Content-Length: 100\r\n", pattern(5))
	o := wait(t, got)
	t.Logf("%v; Close msg %q", o, o.closeMsg)
	first := o.reads[o.firstErr()].err
	if !errors.Is(first, os.ErrDeadlineExceeded) {
		t.Fatalf("expected a deadline error, got %v", first)
	}
	allErr(t, "deadline", o.after(), func(err error) bool { return errors.Is(err, os.ErrDeadlineExceeded) })
}

// ---- http.MaxBytesReader over the body ----

// guard is the wrapped reader: it records its calls and whether one came after an error.
type guard struct {
	r         io.Reader
	calls     int
	got       []byte
	failed    error
	afterFail bool
}

func (g *guard) Read(p []byte) (int, error) {
	g.calls++
	if g.failed != nil {
		g.afterFail = true
	}
	n, err := g.r.Read(p)
	g.got = append(g.got, p[:n]...)
	if err != nil && g.failed == nil {
		g.failed = err
	}
	return n, err
}

type mbRec struct {
	rec
	g *guard
}

func mbProbe(got chan<- mbRec, lim int64) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o mbRec
		defer func() { o.panicked = recover(); got <- o }()
		o.g = &guard{r: r.Body}
		lr := http.MaxBytesReader(w, io.NopCloser(o.g), lim)
		readLoop(&o.rec, lr, 3)
		doClose(&o.rec, r.Body)
	})
}

// The wrapped reader is never called after it returned an error (EOF included), nor after the
// limit; the wrapper's error is sticky (the same value); what it delivered is a prefix of what the
// wrapped reader read.
func TestMaxBytes(t *testing.T) {
	for _, tc := range []struct {
		name     string
		lim      int64
		declared int
		sent     int
		half     bool
	}{
		{"over limit", 3, 10, 10, false},
		{"over limit, large", 100, 1000, 1000, false},
		{"exact limit", 10, 10, 10, false},
		{"under limit", 100, 10, 10, false},
		{"wrapped fails", 100, 1000, 10, true},
		{"wrapped fails past limit", 5, 1000, 10, true},
	} {
		got := make(chan mbRec, 1)
		a := serve(t, mbProbe(got, tc.lim), false)
		c := dial(t, a)
		post(c, fmt.Sprintf("Content-Length: %d\r\n", tc.declared), pattern(tc.sent))
		if tc.half {
			c.CloseWrite()
		}
		var o mbRec
		select {
		case o = <-got:
		case <-time.After(10 * time.Second):
			t.Fatal("handler did not return")
		}
		if o.panicked != nil {
			t.Fatalf("%s: panicked: %v", tc.name, o.panicked)
		}
		t.Logf("%s: %v; wrapped: %d calls, read %d bytes, its error %v", tc.name, o.rec, o.g.calls, len(o.g.got), o.g.failed)
		if o.g.afterFail {
			t.Fatalf("%s: the wrapped reader was called after its error", tc.name)
		}
		if !bytes.HasPrefix(o.g.got, o.data) || int64(len(o.data)) > tc.lim {
			t.Fatalf("%s: delivered bytes not a prefix of the wrapped reader's, or past the limit", tc.name)
		}
		first := o.reads[o.firstErr()].err
		allErr(t, tc.name, o.after(), is(first))
		var mbe *http.MaxBytesError
		if int64(tc.sent) > tc.lim && !errors.As(first, &mbe) {
			t.Fatalf("%s: expected a MaxBytesError, got %v", tc.name, first)
		}
		// After the wrapper's last Read, the wrapped reader's state: no more calls than the
		// Reads up to the first error.
		if o.g.calls > o.firstErr()+1 {
			t.Fatalf("%s: wrapped called %d times, wrapper's first error at Read %d", tc.name, o.g.calls, o.firstErr()+1)
		}
	}
}

// ---- io.ReadAll ----

// io.ReadAll stops at the first error: a reader that panics if read after an error is never hit.
type oneShot struct{ done bool }

var errX = errors.New("x")

func (r *oneShot) Read(p []byte) (int, error) {
	if r.done {
		panic("Read after an error")
	}
	r.done = true
	return copy(p, "abc"), errX
}

func TestReadAllStopsAtError(t *testing.T) {
	b, err := io.ReadAll(&oneShot{})
	if err != errX || string(b) != "abc" {
		t.Fatalf("got %q, %v", b, err)
	}
	// Over a body that fails: the guard sees no call after the error.
	got := make(chan mbRec, 1)
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		var o mbRec
		defer func() { o.panicked = recover(); got <- o }()
		o.g = &guard{r: r.Body}
		o.data, o.closeErr = io.ReadAll(o.g)
		doClose(&o.rec, r.Body)
	}), false)
	c := dial(t, a)
	post(c, "Content-Length: 1000\r\n", pattern(10))
	c.CloseWrite()
	o := <-got
	t.Logf("ReadAll: %d bytes; wrapped calls %d, error %v, after error %v; Close %v",
		len(o.data), o.g.calls, o.g.failed, o.g.afterFail, o.closeErr)
	if o.panicked != nil || o.g.afterFail || o.g.failed != io.ErrUnexpectedEOF {
		t.Fatalf("ReadAll read after an error, or panicked")
	}
}

// A deadline error, then the deadline cleared and the rest of the body sent. HTTP/1 with a
// Content-Length: the error is not sticky (bufio.Reader returns a read error once), later Reads
// deliver the rest and EOF at the end (what bodyFailed leaves unsaid). Chunked: the error is
// sticky (chunkedReader.err), never EOF afterwards (what bodyStreamRead_spec's state after an
// error needs).
func TestDeadlineReset(t *testing.T) {
	for _, ch := range []bool{false, true} {
		got := make(chan rec, 1)
		more := make(chan struct{})
		a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			var o rec
			defer func() { o.panicked = recover(); got <- o }()
			p := make([]byte, 5)
			io.ReadFull(r.Body, p)
			o.data = append(o.data, p...)
			rc := http.NewResponseController(w)
			rc.SetReadDeadline(time.Now().Add(-time.Second))
			n, err := r.Body.Read(p)
			o.reads = append(o.reads, step{n, err})
			rc.SetReadDeadline(time.Time{})
			close(more)
			readLoop(&o, r.Body, 1)
			doClose(&o, r.Body)
		}), false)
		c := dial(t, a)
		if ch {
			fmt.Fprintf(c, "POST / HTTP/1.1\r\nHost: x\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n")
		} else {
			post(c, "Content-Length: 10\r\n", []byte("hello"))
		}
		<-more
		if ch {
			fmt.Fprintf(c, "5\r\nworld\r\n0\r\n\r\n")
		} else {
			c.Write([]byte("world"))
		}
		c.CloseWrite()
		o := wait(t, got)
		t.Logf("chunked=%v: data %q; reads %v; Close %v", ch, o.data, o.reads, o.closeErr)
		if !errors.Is(o.reads[0].err, os.ErrDeadlineExceeded) {
			t.Fatalf("expected a deadline error first")
		}
		if ch {
			allErr(t, "chunked after deadline", o.reads[1:], func(err error) bool { return errors.Is(err, os.ErrDeadlineExceeded) })
		} else if string(o.data) != "helloworld" {
			t.Fatalf("expected the rest after the deadline was cleared")
		}
	}
}
