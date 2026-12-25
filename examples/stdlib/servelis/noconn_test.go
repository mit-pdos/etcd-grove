package servelis

// `(*http.Server).Serve` over a listener that never delivers a connection, and why cmux's HTTP/1 listener is one if every
// client of the port speaks gRPC (`server/embed/serve.go`, the insecure case). Evidence for the proposed axiom
// `ServerServe_noConn_implOk` (Proof/net/http/ServeNoConnProposal.lean) and for `cmux.HTTP1.spec`.

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"log"
	"math"
	"net"
	"net/http"
	"os"
	"os/exec"
	"strings"
	"sync/atomic"
	"syscall"
	"testing"
	"testing/iotest"
	"time"

	"github.com/soheilhy/cmux"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/health"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
)

const preface = "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"

// countLis counts the connections a listener delivers.
type countLis struct {
	net.Listener
	n atomic.Int32
}

func (l *countLis) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err == nil {
		l.n.Add(1)
	}
	return c, err
}

// The motivating program: embed's insecure serve, a gRPC client, then the listener closed. The handler is nil or panics.
func TestCmuxGrpcOnly(t *testing.T) {
	for _, h := range []http.Handler{nil, http.HandlerFunc(func(http.ResponseWriter, *http.Request) { panic("handler") })} {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		m := cmux.New(l)
		srv := &http.Server{Handler: h, ReadHeaderTimeout: 5 * time.Minute, ErrorLog: log.New(io.Discard, "etcdhttp", 0),
			HTTP2: &http.HTTP2Config{MaxConcurrentStreams: math.MaxInt32}}
		httpl := &countLis{Listener: m.Match(cmux.HTTP1())}
		grpcl := &countLis{Listener: m.Match(cmux.HTTP2())}
		httpErr, grpcErr, muxErr := make(chan error, 1), make(chan error, 1), make(chan error, 1)
		go func() { httpErr <- srv.Serve(httpl) }()
		gs := grpc.NewServer()
		healthpb.RegisterHealthServer(gs, health.NewServer())
		go func() { grpcErr <- gs.Serve(grpcl) }()
		go func() { muxErr <- m.Serve() }()

		cc, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
		if err != nil {
			t.Fatal(err)
		}
		if _, err := healthpb.NewHealthClient(cc).Check(context.Background(), &healthpb.HealthCheckRequest{}); err != nil {
			t.Fatal(err)
		}
		cc.Close()
		select {
		case err := <-httpErr:
			t.Fatal("http's Serve returned before the listener was closed: ", err)
		case <-time.After(100 * time.Millisecond):
		}
		l.Close()
		e := <-httpErr
		t.Logf("handler nil: %v; http listener delivered %d, grpc's %d; http Serve: %v; grpc Serve: %v; mux Serve: %v",
			h == nil, httpl.n.Load(), grpcl.n.Load(), e, <-grpcErr, <-muxErr)
		if e == nil || httpl.n.Load() != 0 || grpcl.n.Load() == 0 {
			t.Fatal("unexpected")
		}
	}
}

// blockReader returns the bytes, then blocks until closed.
type blockReader struct {
	r    io.Reader
	done chan struct{}
}

func (b *blockReader) Read(p []byte) (int, error) {
	if n, err := b.r.Read(p); err == nil {
		return n, nil
	}
	<-b.done
	return 0, io.EOF
}

// Every prefix of the preface, the empty and the whole one included, then each end, whole or byte by byte.
func TestMatchersOnPrefixes(t *testing.T) {
	reset := &net.OpError{Op: "read", Net: "tcp", Err: os.NewSyscallError("read", syscall.ECONNRESET)}
	for k := 0; k <= len(preface); k++ {
		row := fmt.Sprintf("%2d %-30q", k, preface[:k])
		for _, end := range []string{"eof", "reset", "block"} {
			for _, oneByte := range []bool{false, true} {
				for _, mt := range []struct {
					name string
					f    cmux.Matcher
					want bool
				}{{"HTTP1", cmux.HTTP1(), false}, {"HTTP2", cmux.HTTP2(), k == len(preface)}} {
					var r io.Reader = bytes.NewReader([]byte(preface[:k]))
					done := make(chan struct{})
					switch end {
					case "reset":
						r = io.MultiReader(r, iotest.ErrReader(reset))
					case "block":
						r = &blockReader{r, done}
					}
					if oneByte {
						r = iotest.OneByteReader(r)
					}
					res := make(chan bool, 1)
					go func() { res <- mt.f(r) }()
					got := ""
					select {
					case b := <-res:
						got = fmt.Sprint(b)
						if b != mt.want {
							t.Errorf("%s on %q then %s (one byte: %v) = %v", mt.name, preface[:k], end, oneByte, b)
						}
					case <-time.After(20 * time.Millisecond):
						if end != "block" {
							t.Errorf("%s on %q then %s blocks", mt.name, preface[:k], end)
						}
						got = "blocks"
					}
					close(done)
					if !oneByte {
						row += fmt.Sprintf(" %s/%s:%-6s", mt.name, end, got)
					}
				}
			}
		}
		t.Log(row)
	}
}

// The same over TCP through the mux, the matchers in embed's order: HTTP1, then HTTP2.
func TestMuxOnPrefixes(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	m := cmux.New(l)
	httpl, h2l := &countLis{Listener: m.Match(cmux.HTTP1())}, &countLis{Listener: m.Match(cmux.HTTP2())}
	for _, x := range []*countLis{httpl, h2l} {
		go func() {
			for {
				if _, err := x.Accept(); err != nil {
					return
				}
			}
		}()
	}
	go m.Serve()
	var open []net.Conn
	for k := 0; k <= len(preface); k++ {
		for _, end := range []string{"eof", "reset", "block"} {
			for _, split := range []bool{false, true} {
				c, err := net.Dial("tcp", l.Addr().String())
				if err != nil {
					t.Fatal(err)
				}
				if split {
					for i := range k {
						c.Write([]byte{preface[i]})
					}
				} else {
					c.Write([]byte(preface[:k]))
				}
				switch end {
				case "eof":
					c.(*net.TCPConn).CloseWrite()
				case "reset":
					if split {
						time.Sleep(2 * time.Millisecond) // let the mux read some of it first
					}
					c.(*net.TCPConn).SetLinger(0)
					c.Close()
				}
				open = append(open, c)
			}
		}
	}
	time.Sleep(300 * time.Millisecond)
	t.Logf("%d connections: HTTP1's listener got %d, HTTP2's %d", len(open), httpl.n.Load(), h2l.n.Load())
	if httpl.n.Load() != 0 {
		t.Fatal("HTTP1 matched a prefix of the preface")
	}
	// The test can see a match: an HTTP/1 request is one.
	c, _ := net.Dial("tcp", l.Addr().String())
	c.Write([]byte("GET / HTTP/1.1\r\n\r\n"))
	time.Sleep(100 * time.Millisecond)
	if httpl.n.Load() != 1 {
		t.Fatal("HTTP1 did not match an HTTP/1 request")
	}
	for _, c := range open {
		c.Close()
	}
	l.Close()
}

// tempErr is a temporary net.Error.
type tempErr struct{}

func (tempErr) Error() string   { return "temporary" }
func (tempErr) Timeout() bool   { return false }
func (tempErr) Temporary() bool { return true }

// failLis fails with temporary errors, then for good.
type failLis struct {
	net.Listener
	temp   int
	closed int
}

func (l *failLis) Accept() (net.Conn, error) {
	if l.temp > 0 {
		l.temp--
		return nil, tempErr{}
	}
	return nil, errors.New("final")
}
func (l *failLis) Close() error   { l.closed++; return errors.New("close") }
func (l *failLis) Addr() net.Addr { panic("Addr called") }

// Serve on Accept's errors, over the configurations `httpSrvCfgOk` allows, with HTTP/2 configured and not.
func TestServeAcceptFails(t *testing.T) {
	var std bytes.Buffer
	log.SetOutput(&std)
	defer log.SetOutput(os.Stderr)
	for _, debug := range []string{"", "http2server=0"} {
		t.Setenv("GODEBUG", debug)
		for _, el := range []*log.Logger{nil, log.New(io.Discard, "", 0)} {
			for _, h2 := range []*http.HTTP2Config{nil, {}, {MaxConcurrentStreams: -1, MaxReadFrameSize: math.MinInt, PingTimeout: -1}} {
				for _, d := range []time.Duration{0, -1, math.MaxInt64} {
					l := &failLis{temp: 3}
					err := (&http.Server{ReadTimeout: d, ReadHeaderTimeout: d, WriteTimeout: d, IdleTimeout: d, ErrorLog: el, HTTP2: h2}).Serve(l)
					if err == nil || err.Error() != "final" || l.closed != 1 {
						t.Fatal(err, l.closed)
					}
				}
			}
		}
	}
	t.Logf("standard logger: %d lines", strings.Count(std.String(), "\n"))
}

type panicWriter struct{}

func (panicWriter) Write([]byte) (int, error) { panic("writer") }

// The limit of both axioms: a nil ErrorLog, the standard logger's writer panics, Accept fails with a temporary error.
func TestServeStdLoggerLimit(t *testing.T) {
	if os.Getenv("SERVELIS_LOG") != "" {
		log.SetOutput(panicWriter{})
		(&http.Server{}).Serve(&failLis{temp: 1})
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=TestServeStdLoggerLimit")
	cmd.Env = append(os.Environ(), "SERVELIS_LOG=1")
	out, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(out), "panic: writer") {
		t.Fatalf("no panic: %v\n%s", err, out)
	}
}
