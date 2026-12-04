package maxbytes

import (
	"bytes"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"
)

// ReqBodyClose_spec: the lease handler's shape (MaxBytesReader, http.Error, then the deferred
// r.Body.Close()) over HTTP/1 with a body under, at, and far over the limit, fixed-length and
// chunked: Close returns, and the client gets the handler's status and bytes.
func TestCloseAfterError(t *testing.T) {
	var closeErr error
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer func() { closeErr = r.Body.Close() }()
		_, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 8))
		if err != nil {
			http.Error(w, "too large", 413)
			return
		}
		w.Write([]byte("ok"))
	}))
	defer srv.Close()
	for _, size := range []int{4, 8, 9, 1 << 20} {
		for _, chunked := range []bool{false, true} {
			var body io.Reader = bytes.NewReader(make([]byte, size))
			if chunked {
				body = io.MultiReader(body) // unknown length: chunked
			}
			resp, err := http.Post(srv.URL, "x", body)
			if err != nil {
				t.Logf("size %d chunked %v: client error %v", size, chunked, err)
				continue
			}
			b, _ := io.ReadAll(resp.Body)
			resp.Body.Close()
			time.Sleep(10 * time.Millisecond)
			t.Logf("size %d chunked %v: status %d body %q, Close() = %v", size, chunked, resp.StatusCode, b, closeErr)
		}
	}
}

// Close of a fixed-length body the client cuts short: the drain's read error.
func TestCloseTruncated(t *testing.T) {
	got := make(chan error, 1)
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got <- r.Body.Close()
	}))
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	c.Write([]byte("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 100\r\n\r\nabc"))
	time.Sleep(50 * time.Millisecond)
	c.(*net.TCPConn).CloseWrite()
	select {
	case err := <-got:
		t.Logf("truncated: Close() = %v (%T)", err, err)
		if err != nil && !strings.Contains(err.Error(), "EOF") {
			t.Fatal(err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("Close blocked")
	}
	c.Close()
}
