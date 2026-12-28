package transport

import (
	"errors"
	"fmt"
	"net"
	"net/http"
	"sync/atomic"
	"testing"
	"time"
)

var errFlaky = errors.New("SetReadDeadline failed once")

type wrapLis struct {
	net.Listener
	f func(net.Conn) net.Conn
}

func (l wrapLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return l.f(c), nil
}

// flaky is a connection whose SetReadDeadline fails once, though it can still be read. A TCP connection is not one.
type flaky struct {
	net.Conn
	fail atomic.Bool
}

func (c *flaky) SetReadDeadline(t time.Time) error {
	if c.fail.CompareAndSwap(true, false) {
		return errFlaky
	}
	return c.Conn.SetReadDeadline(t)
}

func TestGapStartReadErrorNotSticky(t *testing.T) {
	cl, raw := net.Pipe()
	defer cl.Close()
	f := &flaky{Conn: raw}
	sv := &timeoutConn{Conn: f, readTimeout: time.Second}
	go cl.Write([]byte("abc"))
	f.fail.Store(true)
	b := make([]byte, 8)
	n, err := sv.Read(b)
	t.Logf("first Read: %d %v", n, err)
	if err == nil {
		t.Fatal("no error")
	}
	if n, err := sv.Read(b); n != 0 || err == nil {
		t.Errorf("bytes after a failed Read, no deadline set between: %d %v", n, err)
	}
}

func TestGapThroughHTTP(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	conns := make(chan *flaky, 1)
	reqs := make(chan http.Header, 1)
	srv := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { reqs <- r.Header })}
	inner := wrapLis{l, func(c net.Conn) net.Conn { f := &flaky{Conn: c}; conns <- f; return f }}
	go srv.Serve(&rwTimeoutListener{Listener: inner, readTimeout: 2 * time.Second})
	defer srv.Close()
	cl, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer cl.Close()
	f := <-conns
	time.Sleep(50 * time.Millisecond) // the server is in its first Read
	f.fail.Store(true)                // the second Read's startRead fails
	fmt.Fprintf(cl, "GET / HTTP/1.1\r\nHost: x\r\nUser-Agent: y")
	time.Sleep(50 * time.Millisecond)
	fmt.Fprintf(cl, "\r\nX-Important: 1\r\n\r\n")
	// X-Important is lost only if a blank line follows; send the CRLF alone next, as in the issue
	select {
	case h := <-reqs:
		t.Logf("handler ran: %v", h)
		if h.Get("X-Important") == "" {
			t.Error("the handler ran with a header missing")
		}
	case <-time.After(time.Second):
		t.Log("no handler ran")
	}
}
