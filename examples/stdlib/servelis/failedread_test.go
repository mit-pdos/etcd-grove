package servelis

// A connection's Read that failed must keep failing until the server sets the read deadline (Proof/net/ListenerOk.lean,
// RdSt.failed): net/http's header parser drops a Read error and reads on, so with a connection whose next Read succeeds the
// handler gets a request nobody sent. A *net.TCPConn meets it under each timeout of http.Server.

import (
	"io"
	"net"
	"net/http"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

const (
	cutPause = 60 * time.Millisecond // the server's read timeout
	cutReq   = "POST /p HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\nX-A: 1\r\nAccept-Encoding: gzip\r\n\r\nhello"
)

// refreshConn sets a new read deadline before each Read, as etcd's timeoutConn does. sticky: it keeps the error of a failed
// Read, until the server sets the read deadline.
type refreshConn struct {
	net.Conn
	sticky bool
	mu     sync.Mutex
	err    error
}

func (c *refreshConn) Read(p []byte) (int, error) {
	c.mu.Lock()
	err := c.err
	c.mu.Unlock()
	if err != nil {
		return 0, err
	}
	c.Conn.SetReadDeadline(time.Now().Add(cutPause))
	n, err := c.Conn.Read(p)
	if err != nil && c.sticky {
		c.mu.Lock()
		c.err = err
		c.mu.Unlock()
	}
	return n, err
}

func (c *refreshConn) clear() {
	c.mu.Lock()
	c.err = nil
	c.mu.Unlock()
}

func (c *refreshConn) SetReadDeadline(t time.Time) error { c.clear(); return c.Conn.SetReadDeadline(t) }
func (c *refreshConn) SetDeadline(t time.Time) error     { c.clear(); return c.Conn.SetDeadline(t) }

type wrapListener struct {
	net.Listener
	wrap func(net.Conn) net.Conn
}

func (l wrapListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return l.wrap(c), nil
}

// wrongAtCuts sends req twice on one connection, with a pause longer than the read timeout after each of its first bytes in turn, and
// counts the handler's runs and those on a request that was not sent.
func wrongAtCuts(t *testing.T, s *http.Server, wrap func(net.Conn) net.Conn) (runs, wrong int64) {
	t.Helper()
	var nr, nw atomic.Int64
	s.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, err := io.ReadAll(r.Body)
		nr.Add(1)
		if r.Header.Get("X-A") != "1" || r.Header.Get("Accept-Encoding") != "gzip" || err == nil && string(b) != "hello" {
			nw.Add(1)
		}
	})
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go s.Serve(wrapListener{l, wrap})
	defer s.Close()
	full := cutReq + cutReq
	var wg sync.WaitGroup
	for i := 1; i < len(full); i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			c, err := net.Dial("tcp", l.Addr().String())
			if err != nil {
				t.Error(err)
				return
			}
			defer c.Close()
			io.WriteString(c, full[:i])
			time.Sleep(3 * cutPause)
			io.WriteString(c, full[i:])
			c.SetReadDeadline(time.Now().Add(time.Second))
			io.ReadAll(c)
		}()
	}
	wg.Wait()
	return nr.Load(), nw.Load()
}

func TestTCPNoWrongRequestAtAnyCut(t *testing.T) {
	for name, s := range map[string]*http.Server{
		"ReadHeaderTimeout": {ReadHeaderTimeout: cutPause},
		"ReadTimeout":       {ReadTimeout: cutPause},
		"both":              {ReadHeaderTimeout: cutPause, ReadTimeout: time.Minute},
		"IdleTimeout":       {IdleTimeout: cutPause},
	} {
		runs, wrong := wrongAtCuts(t, s, func(c net.Conn) net.Conn { return c })
		if runs == 0 || wrong != 0 {
			t.Errorf("%s: %d runs of the handler, %d on a request nobody sent; want some, 0", name, runs, wrong)
		}
	}
}

func TestReadAfterFailedReadGivesWrongRequest(t *testing.T) {
	runs, wrong := wrongAtCuts(t, &http.Server{}, func(c net.Conn) net.Conn { return &refreshConn{Conn: c} })
	t.Logf("%d runs of the handler, %d on a request nobody sent", runs, wrong)
	if wrong == 0 {
		t.Error("no wrong request: net/http no longer reads on after a failed Read; the contract's clause may be stronger than needed")
	}
}

func TestStickyReadErrorGivesNoWrongRequest(t *testing.T) {
	runs, wrong := wrongAtCuts(t, &http.Server{}, func(c net.Conn) net.Conn { return &refreshConn{Conn: c, sticky: true} })
	if runs == 0 || wrong != 0 {
		t.Errorf("%d runs of the handler, %d on a request nobody sent; want some, 0", runs, wrong)
	}
}

// trailerReq is one chunked request; what looks like a second one is its trailer.
const trailerBody = "POST /p HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n"

// servedAfterTrailerCut sends one request whose trailer comes after the read timeout, and returns the handler's paths.
func servedAfterTrailerCut(t *testing.T, fullDuplex bool) []string {
	t.Helper()
	var mu sync.Mutex
	var paths []string
	s := &http.Server{ReadTimeout: cutPause, IdleTimeout: time.Second}
	s.Handler = http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		paths = append(paths, r.URL.Path)
		mu.Unlock()
		if fullDuplex {
			if err := http.NewResponseController(w).EnableFullDuplex(); err != nil {
				t.Error(err)
			}
		}
		io.ReadAll(r.Body)
	})
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go s.Serve(l)
	defer s.Close()
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	io.WriteString(c, trailerBody)
	time.Sleep(3 * cutPause)
	io.WriteString(c, "GET /trailer HTTP/1.1\r\nHost: a\r\n\r\n")
	c.SetReadDeadline(time.Now().Add(500 * time.Millisecond))
	io.ReadAll(c)
	mu.Lock()
	defer mu.Unlock()
	return paths
}

// The limit the contract states: in full-duplex mode the connection is read on after the failed read of a body's trailer, on a plain
// *net.TCPConn too, so bytes of one request (here not a well-formed trailer) are served as the next.
func TestFullDuplexReadsOnAfterFailedTrailer(t *testing.T) {
	if got := servedAfterTrailerCut(t, false); len(got) != 1 {
		t.Errorf("default mode: handler ran for %q; want /p only", got)
	}
	if got := servedAfterTrailerCut(t, true); len(got) != 2 {
		t.Errorf("full duplex: handler ran for %q; want /p and /trailer (then the contract's limit can go)", got)
	}
}
