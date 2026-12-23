// Package newstream attacks the contract of grpc's client streams (`grpc.ClientConn.NewStream.wp_proof`):
// each test runs a case the contract covers and checks what it promises of the results.
// See notes/axiom-review/newstream.md.
package newstream

import (
	"context"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"os"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/keepalive"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

var bidi = grpc.StreamDesc{ClientStreams: true, ServerStreams: true}

func start(t testing.TB, desc grpc.StreamDesc, h grpc.StreamHandler, so ...grpc.ServerOption) (*grpc.Server, string) {
	t.Helper()
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(so...)
	desc.StreamName, desc.Handler = "B", h
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "S", HandlerType: (*any)(nil), Streams: []grpc.StreamDesc{desc}}, struct{}{})
	go s.Serve(lis)
	t.Cleanup(s.Stop)
	return s, lis.Addr().String()
}

func dial(t testing.TB, addr string, ds ...grpc.DialOption) *grpc.ClientConn {
	t.Helper()
	c, err := grpc.NewClient("passthrough:///"+addr, append(ds, grpc.WithTransportCredentials(insecure.NewCredentials()))...)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	return c
}

// shape checks the dynamic type of a stream's error: *status.Error, or io.EOF itself (grpcErrShape).
func shape(t testing.TB, err error) {
	t.Helper()
	if ty := fmt.Sprintf("%T", err); err != io.EOF && ty != "*status.Error" {
		t.Errorf("error of type %s: %v", ty, err)
	}
}

// recvAll receives until an error, checking that the messages are "0", "1", ... in order.
func recvAll(t testing.TB, cs grpc.ClientStream) (int, error) {
	for n := 0; ; n++ {
		m := new(wrapperspb.StringValue)
		if err := cs.RecvMsg(m); err != nil {
			shape(t, err)
			return n, err
		}
		if m.Value != fmt.Sprint(n) {
			t.Errorf("message %d is %q", n, m.Value)
		}
	}
}

func sendN(ss grpc.ServerStream, n int) error {
	for i := range n {
		if err := ss.SendMsg(wrapperspb.String(fmt.Sprint(i))); err != nil {
			return err
		}
	}
	return nil
}

type okErr struct{}

func (okErr) Error() string              { return "an error whose status is OK" }
func (okErr) GRPCStatus() *status.Status { return status.New(codes.OK, "") }

// TestStatusOKError: a handler's error whose status is OK reaches the client as io.EOF, after every message.
func TestStatusOKError(t *testing.T) {
	_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error { sendN(ss, 3); return okErr{} })
	c := dial(t, a)
	for range 300 {
		cs, err := c.NewStream(context.Background(), &bidi, "/S/B")
		if err != nil {
			t.Fatal(err)
		}
		if n, err := recvAll(t, cs); n != 3 || err != io.EOF {
			t.Fatalf("%d messages, %v", n, err)
		}
		if n, err := recvAll(t, cs); n != 0 || err != io.EOF {
			t.Fatalf("after the end: %d messages, %v", n, err)
		}
	}
}

// child runs this test again in a process of its own, with NEWSTREAM=mode.
func child(mode string, env ...string) *exec.Cmd {
	cmd := exec.Command(os.Args[0], "-test.run=^TestChild$", "-test.v")
	cmd.Env = append(append(os.Environ(), "NEWSTREAM="+mode), env...)
	return cmd
}

type twoCreds struct{ mode string }

func (c twoCreds) GetRequestMetadata(context.Context, ...string) (map[string]string, error) {
	if c.mode == "credsPanic" {
		panic("creds")
	}
	return nil, fmt.Errorf("wrapped: %w", status.Error(codes.Unauthenticated, "x"))
}
func (twoCreds) RequireTransportSecurity() bool { return false }

// TestChild is the body of the child processes; it does nothing on its own.
func TestChild(t *testing.T) {
	switch mode := os.Getenv("NEWSTREAM"); mode {
	case "server": // a server whose handler panics after one message
		_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error {
			sendN(ss, 1)
			time.Sleep(20 * time.Millisecond)
			panic("handler")
		})
		fmt.Println("ADDR", a)
		time.Sleep(10 * time.Second)
	case "write", "read", "credsPanic", "retryBuffer":
		_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error { return nil })
		o := map[string]grpc.DialOption{"write": grpc.WithWriteBufferSize(math.MaxInt), "read": grpc.WithReadBufferSize(math.MaxInt),
			"credsPanic":  grpc.WithPerRPCCredentials(twoCreds{mode}),
			"retryBuffer": grpc.WithDefaultCallOptions(grpc.MaxRetryRPCBufferSize(-1))}[mode]
		cs, err := dial(t, a, o).NewStream(context.Background(), &bidi, "/S/B")
		if err == nil {
			recvAll(t, cs)
		}
	}
}

// TestHandlerPanics: a panicking handler ends its server's process; the client gets a status error, never io.EOF.
func TestHandlerPanics(t *testing.T) {
	cmd := child("server")
	out, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	var a string
	for w := ""; w != "ADDR"; {
		if _, err := fmt.Fscan(out, &w); err != nil {
			t.Fatal(err)
		}
	}
	fmt.Fscan(out, &a)
	cs, err := dial(t, a).NewStream(context.Background(), &bidi, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	n, err := recvAll(t, cs)
	if n > 1 || err == io.EOF {
		t.Errorf("%d messages, %v", n, err)
	}
	if cmd.Wait() == nil {
		t.Error("the server survived its handler's panic")
	}
	fmt.Printf("handler panics: client got %d messages, then %v\n", n, err)
}

// TestOutsideNewClient: settings that panic and that the contracts exclude: the first three by NewClient's only
// (the connection predicate does not say so), the last by the call options' (grpcScalarOptTys, no default options).
// The model (tag grpcmodel) has no buffers, so the two sizes are harmless there.
func TestOutsideNewClient(t *testing.T) {
	for mode, want := range map[string]string{"write": "makeslice", "read": "makeslice", "credsPanic": "panic: creds", "retryBuffer": "nil pointer dereference"} {
		if model && (mode == "write" || mode == "read") {
			continue
		}
		if out, err := child(mode).CombinedOutput(); err == nil || !strings.Contains(string(out), want) {
			t.Errorf("%s: no panic: %v\n%s", mode, err, out)
		}
	}
}

// TestWrapped: likewise, two sources of an error that is not a *status.Error.
func TestWrapped(t *testing.T) {
	_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error { return status.Error(codes.Unavailable, "no") })
	_, err := dial(t, a, grpc.WithPerRPCCredentials(twoCreds{})).NewStream(context.Background(), &bidi, "/S/B")
	fmt.Printf("credentials' wrapped status error: %T\n", err)
	if err == nil || fmt.Sprintf("%T", err) == "*status.Error" {
		t.Error("credentials: not wrapped")
	}
	if model { // a retry policy is not modelled
		return
	}
	c := dial(t, a, grpc.WithDefaultServiceConfig(`{"methodConfig":[{"name":[{}],"retryPolicy":{"maxAttempts":2,"initialBackoff":"0.001s","maxBackoff":"0.001s","backoffMultiplier":1,"retryableStatusCodes":["UNAVAILABLE"]}}]}`))
	cs, err := c.NewStream(context.Background(), &bidi, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	err = cs.RecvMsg(new(wrapperspb.StringValue))
	fmt.Printf("retry policy exhausted: %T\n", err)
	if err == nil || fmt.Sprintf("%T", err) == "*status.Error" {
		t.Error("retry policy: not wrapped")
	}
}

// optCase is a call option, and whether a call with it succeeds.
type optCase struct {
	o  grpc.CallOption
	ok bool
}

// TestCompression: the call options that name a compressor or a codec, registered or not.
func TestCompression(t *testing.T) {
	_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error {
		if err := ss.RecvMsg(new(wrapperspb.StringValue)); err != nil {
			return err
		}
		return sendN(ss, 3)
	})
	c := dial(t, a)
	for _, x := range append(compressors, []optCase{{grpc.CallContentSubtype("proto"), true},
		{grpc.CallContentSubtype("none-such"), false}, {grpc.MaxCallRecvMsgSize(-1), false}, {grpc.MaxCallSendMsgSize(-1), false},
		{grpc.StaticMethod(), true}, {grpc.WaitForReady(true), true}}...) {
		cs, err := c.NewStream(context.Background(), &bidi, "/S/B", x.o)
		n := 0
		if err == nil {
			m := wrapperspb.String(strings.Repeat("x", 100_000))
			if err := cs.SendMsg(m); err != nil {
				shape(t, err)
			}
			n, err = recvAll(t, cs)
		} else {
			shape(t, err)
		}
		if (n == 3 && err == io.EOF) != x.ok || (!x.ok && err == io.EOF) {
			t.Errorf("%T%v: %d messages, %v", x.o, x.o, n, err)
		}
	}
}

// TestInterceptor: an interceptor may call grpc's streamer several times, and after NewStream has returned.
func TestInterceptor(t *testing.T) {
	var runs atomic.Int32
	_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error { runs.Add(1); return sendN(ss, 2) })
	var late func() (grpc.ClientStream, error)
	c := dial(t, a, grpc.WithStreamInterceptor(func(ctx context.Context, d *grpc.StreamDesc, cc *grpc.ClientConn, m string, s grpc.Streamer, os ...grpc.CallOption) (grpc.ClientStream, error) {
		late = func() (grpc.ClientStream, error) { return s(ctx, d, cc, m, os...) }
		first, err := late()
		if err != nil {
			return nil, err
		}
		if n, err := recvAll(t, first); n != 2 || err != io.EOF {
			t.Errorf("first: %d, %v", n, err)
		}
		return late()
	}))
	cs, err := c.NewStream(context.Background(), &bidi, "/S/B")
	for range 2 {
		if err != nil {
			t.Fatal(err)
		}
		if n, err := recvAll(t, cs); n != 2 || err != io.EOF {
			t.Errorf("%d, %v", n, err)
		}
		cs, err = late()
	}
	if err == nil {
		recvAll(t, cs)
	}
	if runs.Load() != 4 {
		t.Errorf("%d runs", runs.Load())
	}
	if _, err := dial(t, a, grpc.WithStreamInterceptor(nil)).NewStream(context.Background(), &bidi, "/S/B"); err != nil {
		t.Errorf("a nil interceptor: %v", err)
	}
}

// TestGracefulStop: streams opened around a GracefulStop. An io.EOF comes after every message, or before any
// (grpc-go issue 9443); no message is lost, repeated or reordered; each stream runs at most one handler.
func TestGracefulStop(t *testing.T) {
	var full, empty, failed atomic.Int32
	for round := range 1000 {
		var mu sync.Mutex
		runs := map[string]int{}
		s, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error {
			m := new(wrapperspb.StringValue)
			if err := ss.RecvMsg(m); err != nil {
				return err
			}
			mu.Lock()
			runs[m.Value]++
			mu.Unlock()
			return sendN(ss, 5)
		})
		c := dial(t, a)
		// The connection is up before the race: a stream whose handler ran, its request not sent. (One try, but
		// for the model with random choices, GRPC_MODEL_CHOOSE=random, which may refuse the first ones.)
		for try := 0; ; try++ {
			cs, err := c.NewStream(context.Background(), &bidi, "/S/B")
			if err == nil {
				cs.CloseSend()
				if err = cs.RecvMsg(new(wrapperspb.StringValue)); err == nil {
					t.Error("a message without a request")
				}
			}
			if status.Code(err) == codes.Unknown { // the handler's io.EOF
				break
			}
			if !model || try == 1000 {
				t.Fatal(err)
			}
		}
		var wg sync.WaitGroup
		for i := range 16 {
			wg.Go(func() {
				if i == 8 {
					time.Sleep(time.Duration(round) * time.Microsecond / 2)
					s.GracefulStop()
					return
				}
				ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
				defer cancel()
				cs, err := c.NewStream(ctx, &bidi, "/S/B")
				if err != nil {
					shape(t, err)
					failed.Add(1)
					return
				}
				if err := cs.SendMsg(wrapperspb.String(fmt.Sprint(i))); err != nil {
					shape(t, err)
				}
				switch n, err := recvAll(t, cs); {
				case errors.Is(err, io.EOF) && n == 5:
					full.Add(1)
				case errors.Is(err, io.EOF) && n == 0:
					empty.Add(1)
				case errors.Is(err, io.EOF):
					t.Errorf("io.EOF after %d of 5 messages", n)
				default:
					failed.Add(1)
				}
			})
		}
		wg.Wait()
		c.Close()
		for i, n := range runs {
			if n > 1 {
				t.Errorf("stream %s ran %d handlers", i, n)
			}
		}
	}
	fmt.Printf("GracefulStop: %d complete, %d io.EOF before any message, %d failed\n", full.Load(), empty.Load(), failed.Load())
	if full.Load() == 0 || failed.Load() == 0 {
		t.Error("the stop did not race with the streams")
	}
}

// TestKeepalive: the client's keepalive parameters, which the connection predicate leaves free.
func TestKeepalive(t *testing.T) {
	_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error { return sendN(ss, 3) })
	ok, total := 0, 0
	for _, d := range []time.Duration{math.MinInt64, -1, 0, 1, math.MaxInt64} {
		for _, e := range []time.Duration{math.MinInt64, -1, 0, 1, math.MaxInt64} {
			c := dial(t, a, grpc.WithKeepaliveParams(keepalive.ClientParameters{Time: d, Timeout: e, PermitWithoutStream: true}))
			ctx, cancel := context.WithTimeout(context.Background(), 300*time.Millisecond)
			cs, err := c.NewStream(ctx, &bidi, "/S/B")
			if err == nil {
				_, err = recvAll(t, cs)
			}
			shape(t, err)
			if total++; err == io.EOF {
				ok++
			}
			cancel()
		}
	}
	fmt.Printf("keepalive: %d of %d complete, the others a status error\n", ok, total)
	if ok == 0 {
		t.Error("no stream completed")
	}
}
