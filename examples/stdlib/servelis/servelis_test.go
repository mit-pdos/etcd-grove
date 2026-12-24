// Package servelis: what `(*grpc.Server).Serve` and `(*http.Server).Serve` ask of the listener and the connections they
// are given beyond the methods of net.Listener and net.Conn. A type with a panicking (or nil-returning) method of the
// right name makes the real server, or a handler, panic, so the contract of a served listener
// (Proof/net/ListenerOk.lean: lisSharedOk, connOptOk, netErrTree) excludes it.
package servelis

import (
	"errors"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"strings"
	"syscall"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/mem"
)

// grpc calls channelz.GetSocketOption(lis) (v1.84.0 server.go:933), whether or not channelz is on.
type sysLis struct{ net.Listener }

func (sysLis) SyscallConn() (syscall.RawConn, error) { return nil, nil }

// grpc's framer asks the connection for ReadOnReady (v1.84.0 internal/transport/http_util.go:432).
type readyConn struct{ net.Conn }

func (readyConn) ReadOnReady(int, mem.BufferPool) (*[]byte, int, error) { panic("ReadOnReady") }

type readyLis struct{ net.Listener }

func (l readyLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return readyConn{c}, nil
}

func TestListenerSyscallConn(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("Serve did not panic")
		}
	}()
	grpc.NewServer().Serve(sysLis{l})
}

// The connection is read on a goroutine of grpc's, so the panic ends the process: run it in a child.
func TestConnReadOnReady(t *testing.T) {
	if os.Getenv("SERVELIS_CHILD") != "" {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		go grpc.NewServer().Serve(readyLis{l})
		c, err := net.Dial("tcp", l.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		c.Write([]byte("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"))
		time.Sleep(2 * time.Second)
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=TestConnReadOnReady")
	cmd.Env = append(os.Environ(), "SERVELIS_CHILD=1")
	out, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(out), "panic: ReadOnReady") {
		t.Fatalf("the server did not panic: %v\n%s", err, out)
	}
}

// net/http gives a handler the error of the connection's Read as it is, so errors.Is of a body's error calls that error's
// Unwrap.
type badErr struct{}

func (badErr) Error() string { return "bad" }
func (badErr) Unwrap() error { panic("Unwrap") }

type badErrConn struct{ net.Conn }

func (c badErrConn) Read(p []byte) (int, error) {
	n, err := c.Conn.Read(p)
	if err != nil {
		return n, badErr{}
	}
	return n, nil
}

type badErrLis struct{ net.Listener }

func (l badErrLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	return badErrConn{c}, nil
}

func TestBodyErrorUnwrap(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	res := make(chan any, 1)
	go http.Serve(badErrLis{l}, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		defer func() { res <- recover() }()
		_, err := io.ReadAll(r.Body)
		errors.Is(err, http.ErrHandlerTimeout)
	}))
	c, err := net.Dial("tcp", l.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	c.Write([]byte("POST / HTTP/1.1\r\nHost: x\r\nContent-Length: 10\r\n\r\nabc"))
	c.Close()
	select {
	case p := <-res:
		if p != "Unwrap" {
			t.Fatalf("the handler did not panic in Unwrap: %v", p)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("no handler ran")
	}
}
