package servelis

// What the two servers do after an error of a connection's Read or Write that is of a kind, or at a moment, that no
// *net.TCPConn's is. Each connection here loses and adds no byte, and each makes the real server do what its contract with a
// handler or a client says it does not. So the contract (Proof/net/ListenerOk.lean) has: io.EOF is final (connReadOk), and any
// other error is an *net.OpError (connErrOk). It also asks that a promoted ReadFrom comes with the promoted Write (connOptOk),
// which excludes failOnceConn but not the connections of readfrom_test.go.

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"golang.org/x/net/http2"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// wrapLis wraps each connection it accepts.
type wrapLis struct {
	net.Listener
	wrap func(net.Conn) net.Conn
}

func (l wrapLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return l.wrap(c), nil
}

func listen(t *testing.T, wrap func(net.Conn) net.Conn) net.Listener {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	return wrapLis{l, wrap}
}

// eofConn returns io.EOF once, after 4 bytes of the first body, then the rest.
type eofConn struct {
	net.Conn
	buf      []byte
	cut, eof bool
}

func (e *eofConn) Read(p []byte) (int, error) {
	if len(e.buf) == 0 {
		b := make([]byte, 4096)
		n, err := e.Conn.Read(b)
		if n == 0 {
			return 0, err
		}
		e.buf = b[:n]
	}
	k := len(e.buf)
	if !e.cut {
		if i := bytes.Index(e.buf, []byte("\r\n\r\n")); i >= 0 && k > i+8 {
			k, e.cut = i+8, true
		}
	} else if !e.eof {
		e.eof = true
		return 0, io.EOF
	}
	n := copy(p, e.buf[:k])
	e.buf = e.buf[n:]
	return n, nil
}

// net/http takes io.EOF for the end of a body and reads what follows as the next request (go1.27.3 net/http/transfer.go,
// (*body).readLocked and Close): the only request sent is a POST, and the handler gets a DELETE that was in its body.
func TestTransientEOFSmugglesRequest(t *testing.T) {
	l := listen(t, func(c net.Conn) net.Conn { return &eofConn{Conn: c} })
	got := make(chan string, 4)
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.ReadAll(r.Body)
		got <- r.Method
	}))
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	const body = "AAAADELETE /evil HTTP/1.1\r\nHost: a\r\n\r\n"
	req, _ := http.NewRequest("POST", "http://a/ok", strings.NewReader(body))
	var b bytes.Buffer
	req.Write(&b)
	c.Write(b.Bytes())
	for _, want := range []string{"POST", "DELETE"} {
		select {
		case m := <-got:
			if m != want {
				t.Fatalf("the handler got %s, want %s", m, want)
			}
		case <-time.After(5 * time.Second):
			t.Fatalf("the handler got no %s", want)
		}
	}
}

// streamErrConn reports the first expiry of a read deadline of its own as an http2.StreamError.
type streamErrConn struct {
	net.Conn
	done bool
}

func (c *streamErrConn) Read(p []byte) (int, error) {
	if c.done {
		return c.Conn.Read(p)
	}
	c.Conn.SetReadDeadline(time.Now().Add(200 * time.Millisecond))
	n, err := c.Conn.Read(p)
	if err != nil && n == 0 {
		c.done = true
		c.Conn.SetReadDeadline(time.Time{})
		return 0, http2.StreamError{StreamID: 1, Code: http2.ErrCodeRefusedStream}
	}
	return n, err
}

// grpc takes a Read error of type http2.StreamError for the framer's: it resets the stream and goes on (v1.84.0
// internal/transport/http2_server.go, HandleStreams). The client retries a refused stream, and one Invoke runs the handler
// twice.
func TestStreamErrorRunsHandlerTwice(t *testing.T) {
	l := listen(t, func(c net.Conn) net.Conn { return &streamErrConn{Conn: c} })
	var runs atomic.Int32
	h := func(_ any, _ context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
		in := new(wrapperspb.StringValue)
		if err := dec(in); err != nil {
			return nil, err
		}
		if runs.Add(1) == 1 {
			time.Sleep(600 * time.Millisecond)
		}
		return in, nil
	}
	s := grpc.NewServer()
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "x.X", HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{MethodName: "M", Handler: h}}}, struct{}{})
	go s.Serve(l)
	defer s.Stop()
	cc, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	if err := cc.Invoke(ctx, "/x.X/M", wrapperspb.String("hi"), new(wrapperspb.StringValue)); err != nil {
		t.Fatal(err)
	}
	if n := runs.Load(); n != 2 {
		t.Fatalf("one Invoke ran the handler %d times, want 2", n)
	}
}

// failOnceConn's first Write writes nothing and fails; its ReadFrom is the *net.TCPConn's.
type failOnceConn struct {
	*net.TCPConn
	failed bool
}

func (c *failOnceConn) Write(p []byte) (int, error) {
	if !c.failed {
		c.failed = true
		return 0, errors.New("not now")
	}
	return c.TCPConn.Write(p)
}

// (*http.response).ReadFrom ignores the error of the flush before it, then copies into the connection's own ReadFrom
// (go1.27.3 net/http/server.go): the header is lost and the client reads the body as the response.
func TestWriteErrorForgesResponse(t *testing.T) {
	l := listen(t, func(c net.Conn) net.Conn { return &failOnceConn{TCPConn: c.(*net.TCPConn)} })
	const forged = "HTTP/1.1 201 Forged\r\nContent-Length: 0\r\n\r\n"
	body := strings.Repeat("x", 512) + forged // the first 512 bytes go with the header
	go http.Serve(l, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", strconv.Itoa(len(body)))
		io.Copy(w, struct{ io.Reader }{strings.NewReader(body)})
	}))
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	c.SetDeadline(time.Now().Add(5 * time.Second))
	io.WriteString(c, "GET / HTTP/1.1\r\nHost: a\r\n\r\n")
	res, err := http.ReadResponse(bufio.NewReader(c), nil)
	if err != nil {
		t.Fatal(err)
	}
	if res.StatusCode != 201 {
		t.Fatalf("status %d, want the forged 201", res.StatusCode)
	}
}
