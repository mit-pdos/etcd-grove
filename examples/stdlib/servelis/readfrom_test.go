package servelis

// Connections that meet the contract (Proof/net/ListenerOk.lean) and make (*http.response).ReadFrom send a body without its
// header: it ignores the error of the flush before it, then calls the connection's ReadFrom (go1.27.3 net/http/server.go:609).
// The contract does not exclude them (connOptOk's limit), so it is not enough for a handler that copies to its response writer.
// A handler that only calls Write and Flush is not affected (TestWriteOnlyHandlerNotForged).

import (
	"bytes"
	"io"
	"net"
	"net/http"
	"strings"
	"testing"
	"time"
)

const forgedOK = "HTTP/1.1 200 OK\r\nContent-Length: 6\r\nConnection: close\r\n\r\nFORGED"

// deadlineConn's Write and ReadFrom are the *net.TCPConn's own, each after a call any thread may make: it sets the write
// deadline.
type deadlineConn struct{ *net.TCPConn }

func (c deadlineConn) Write(p []byte) (int, error) {
	c.TCPConn.SetWriteDeadline(time.Unix(1, 0))
	return c.TCPConn.Write(p)
}

func (c deadlineConn) ReadFrom(r io.Reader) (int64, error) {
	c.TCPConn.SetWriteDeadline(time.Time{})
	return c.TCPConn.ReadFrom(r)
}

func wrapDeadline(c net.Conn) net.Conn { return deadlineConn{c.(*net.TCPConn)} }

// expiredThenCleared returns the *net.TCPConn itself, its write deadline past; another goroutine clears it 50 ms later.
func expiredThenCleared(c net.Conn) net.Conn {
	c.SetWriteDeadline(time.Unix(1, 0))
	go func() {
		time.Sleep(50 * time.Millisecond)
		c.SetWriteDeadline(time.Time{})
	}()
	return c
}

func noWrap(c net.Conn) net.Conn { return c }

// slowParts returns its parts one Read at a time, 150 ms apart.
type slowParts struct {
	parts []string
	i     int
}

func (s *slowParts) Read(p []byte) (int, error) {
	if s.i == len(s.parts) {
		return 0, io.EOF
	}
	if s.i > 0 {
		time.Sleep(150 * time.Millisecond)
	}
	n := copy(p, s.parts[s.i])
	s.i++
	return n, nil
}

func get(t *testing.T, wrap func(net.Conn) net.Conn, h http.HandlerFunc) (int, string, error) {
	l := listen(t, wrap)
	go http.Serve(l, h)
	c := http.Client{Transport: &http.Transport{DisableKeepAlives: true}, Timeout: 5 * time.Second}
	r, err := c.Get("http://" + l.Addr().String() + "/")
	if err != nil {
		return 0, "", err
	}
	defer r.Body.Close()
	b, err := io.ReadAll(r.Body)
	return r.StatusCode, string(b), err
}

// copyHandler answers 201 with 2000 bytes, by io.Copy: the first 512 are sniffed, the rest goes to the connection's ReadFrom.
func copyHandler(w http.ResponseWriter, r *http.Request) {
	body := strings.Repeat("x", 512) + forgedOK
	w.Header().Set("Content-Length", "2000")
	w.WriteHeader(201)
	io.Copy(w, struct{ io.Reader }{io.MultiReader(strings.NewReader(body), bytes.NewReader(make([]byte, 2000-len(body))))})
}

func slowHandlerParts() *slowParts {
	return &slowParts{parts: []string{strings.Repeat("x", 512), forgedOK}}
}

func TestCopyHandlerPlainConn(t *testing.T) {
	st, b, err := get(t, noWrap, copyHandler)
	if st != 201 || len(b) != 2000 || err != nil {
		t.Fatalf("got %d, %d bytes, %v; want 201 and 2000 bytes", st, len(b), err)
	}
}

func TestDeadlineWrapperForgesResponse(t *testing.T) {
	st, b, err := get(t, wrapDeadline, copyHandler)
	if st != 200 || b != "FORGED" {
		t.Fatalf("got %d %q, %v; want the forged 200", st, b, err)
	}
}

func TestClearedDeadlineForgesResponse(t *testing.T) {
	st, b, err := get(t, expiredThenCleared, func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "2000")
		w.WriteHeader(201)
		io.Copy(w, slowHandlerParts())
	})
	if st != 200 || b != "FORGED" {
		t.Fatalf("got %d %q, %v; want the forged 200", st, b, err)
	}
}

// The same two connections and a handler that only calls Write and Flush: the client gets no response at all.
func TestWriteOnlyHandlerNotForged(t *testing.T) {
	for _, wrap := range []func(net.Conn) net.Conn{wrapDeadline, expiredThenCleared} {
		st, b, err := get(t, wrap, func(w http.ResponseWriter, r *http.Request) {
			w.WriteHeader(201)
			s, p := slowHandlerParts(), make([]byte, 4096)
			for {
				n, err := s.Read(p)
				if err != nil {
					return
				}
				w.Write(p[:n])
				w.(http.Flusher).Flush()
			}
		})
		if err == nil {
			t.Fatalf("got a response: %d %q", st, b)
		}
	}
}
