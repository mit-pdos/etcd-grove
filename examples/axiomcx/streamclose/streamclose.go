// Package streamclose: programs against the HTTP boundary's stream contract (`http.streamHas` =
// `streamReads` ∗ `streamCloseOk`, `Proof/net/http/Boundary.lean`) as `http.NewRequest_spec` and
// `http.roundTripperOk` use it (notes/axiom-review/http-stream-close.md). Each program builds a
// request with `http.NewRequest("POST", url, body)` over a streamed body whose `Read` keeps
// `streamReaderOk` (it yields "abc", then io.EOF; or fails), whose `Close` (if any) returns, and
// sends it with `(&http.Transport{}).RoundTrip` to a `http.Serve` server on loopback.
package streamclose

import (
	"io"
	"net"
	"net/http"
	"strings"
	"time"
)

// The programs' addresses.
const (
	AddrWriteTo       = "127.0.0.1:23941"
	AddrWriteToCloser = "127.0.0.1:23942"
	AddrWriteToBytes  = "127.0.0.1:23943"
	AddrReadErr       = "127.0.0.1:23944"
)

// abcReader: reads "abc", then io.EOF (each Read from the start state `[]` yields a prefix of
// "abc"; io.EOF only at "abc": streamReaderOk with Pre x := x <+: "abc", Φ x := x = "abc").
type abcReader struct{ off int }

func (r *abcReader) Read(p []byte) (int, error) {
	if r.off >= 3 {
		return 0, io.EOF
	}
	n := copy(p, "abc"[r.off:])
	r.off += n
	return n, nil
}

// wtReader: an abcReader whose WriteTo panics. Not an io.ReadCloser, so streamCloseOk is vacuous
// of it, and streamReads only speaks of Read: streamHas holds.
type wtReader struct{ abcReader }

func (r *wtReader) WriteTo(w io.Writer) (int64, error) {
	panic("streamclose: the request body's WriteTo")
}

// wtCloser: wtReader with a Close that returns nil (streamCloseOk holds of it).
type wtCloser struct{ wtReader }

func (r *wtCloser) Close() error { return nil }

// evilWriteTo: an abcReader whose WriteTo writes "evil" (not a prefix of "abc") and returns.
// Its Read keeps Pre x := x <+: "abc"; no panic in the client at all.
type evilWriteTo struct{ abcReader }

func (r *evilWriteTo) WriteTo(w io.Writer) (int64, error) {
	n, err := io.WriteString(w, "evil")
	return int64(n), err
}

// badErr: an error whose Error panics.
type badErr struct{}

func (badErr) Error() string { panic("streamclose: the body error's Error") }

// errReader: a streamed body whose Read fails with badErr (n = 0, p unchanged: streamReaderOk
// holds, since err ≠ io.EOF and Pre [] holds).
type errReader struct{}

func (errReader) Read(p []byte) (int, error) { return 0, badErr{} }

func serve(addr string, h http.Handler) bool {
	l, err := net.Listen("tcp", addr)
	if err != nil {
		return false
	}
	go http.Serve(l, h)
	return true
}

// drain: reads the body and answers 200.
type drain struct{}

func (drain) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	io.ReadAll(r.Body)
	w.WriteHeader(200)
}

// prefixCheck: the server's side of the protocol: it passes the body it read to the program's
// main goroutine (net/http's server recovers a handler's panic, so the check is not in the
// handler), which panics unless it is a prefix of "abc" (what the stream's Pre promises the
// handler's reads, through reqSendOk).
type prefixCheck struct{ got chan string }

func (h prefixCheck) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	bs, _ := io.ReadAll(r.Body)
	h.got <- string(bs)
	w.WriteHeader(200)
}

func roundTrip(addr string, body io.Reader) (*http.Response, error) {
	req, err := http.NewRequest("POST", "http://"+addr+"/x", body)
	if err != nil {
		return nil, err
	}
	return (&http.Transport{}).RoundTrip(req)
}

// MainWriteTo: the transport copies the body with io.CopyBuffer, which calls its WriteTo.
func MainWriteTo() {
	if !serve(AddrWriteTo, drain{}) {
		return
	}
	resp, err := roundTrip(AddrWriteTo, &wtReader{})
	if err == nil {
		resp.Body.Close()
	}
	time.Sleep(time.Second)
}

// MainWriteToCloser: the same with an io.ReadCloser body (kept by NewRequest, wrapped by the
// transport in a readTrackingBody, which writeBody unwraps).
func MainWriteToCloser() {
	if !serve(AddrWriteToCloser, drain{}) {
		return
	}
	resp, err := roundTrip(AddrWriteToCloser, &wtCloser{})
	if err == nil {
		resp.Body.Close()
	}
	time.Sleep(time.Second)
}

// MainWriteToBytes: a WriteTo that does not panic, but sends bytes outside the stream's Pre; the
// server's handler, which the boundary promises reads only Pre's prefixes, panics.
func MainWriteToBytes() {
	got := make(chan string, 1)
	if !serve(AddrWriteToBytes, prefixCheck{got}) {
		return
	}
	go roundTrip(AddrWriteToBytes, &evilWriteTo{})
	bs := <-got
	if !strings.HasPrefix("abc", bs) {
		panic("streamclose: the server read " + bs + ", not a prefix of abc")
	}
}

// MainReadErr: RoundTrip returns the body's Read error itself; roundTripperOk says its Error()
// returns (errStrOk), and the caller calls it.
func MainReadErr() {
	if !serve(AddrReadErr, drain{}) {
		return
	}
	_, err := roundTrip(AddrReadErr, errReader{})
	if err != nil {
		_ = err.Error()
	}
}
