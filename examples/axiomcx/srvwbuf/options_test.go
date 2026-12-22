package srvwbuf

import (
	"context"
	"math"
	"net"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/keepalive"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// serve runs a server with the option o and makes three calls to it, each on a connection of its own, of a
// handler that echoes the request; it returns how many succeeded.
func serve(t *testing.T, o grpc.ServerOption) int {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(o)
	defer s.Stop()
	s.RegisterService(&grpc.ServiceDesc{ServiceName: "S", HandlerType: (*any)(nil), Methods: []grpc.MethodDesc{{
		MethodName: "M", Handler: func(srv any, ctx context.Context, dec func(any) error, ic grpc.UnaryServerInterceptor) (any, error) {
			in := new(wrapperspb.StringValue)
			if err := dec(in); err != nil {
				return nil, err
			}
			return in, nil
		}}}}, struct{}{})
	go s.Serve(lis)
	ok, big := 0, wrapperspb.String(strings.Repeat("x", 200_000)) // over the default window, under every limit
	for range 3 {
		c, err := grpc.NewClient("passthrough:///"+lis.Addr().String(),
			grpc.WithTransportCredentials(insecure.NewCredentials()),
			grpc.WithKeepaliveParams(keepalive.ClientParameters{Time: time.Second, PermitWithoutStream: true}))
		if err != nil {
			t.Fatal(err)
		}
		ctx, cancel := context.WithTimeout(context.Background(), time.Second)
		if c.Invoke(ctx, "/S/M", big, new(wrapperspb.StringValue)) == nil {
			ok++
		}
		cancel()
		c.Close()
	}
	return ok
}

func age(d time.Duration) grpc.ServerOption {
	return grpc.KeepaliveParams(keepalive.ServerParameters{MaxConnectionAge: d})
}

// TestOptionsPanic: each option crashes the server's process once a client connects.
func TestOptionsPanic(t *testing.T) {
	opts := map[string]grpc.ServerOption{
		"write": grpc.WriteBufferSize(math.MaxInt), "read": grpc.ReadBufferSize(math.MaxInt),
		"age1": age(1), "age9": age(9), "ageNeg": age(-time.Second),
	}
	if n := os.Getenv("SRVWBUF_OPTION"); n != "" {
		serve(t, opts[n])
		return
	}
	for n := range opts {
		cmd := exec.Command(os.Args[0], "-test.run=^TestOptionsPanic$")
		cmd.Env = append(os.Environ(), "SRVWBUF_OPTION="+n)
		out, err := cmd.CombinedOutput()
		if err == nil || !(strings.Contains(string(out), "makeslice: len out of range") ||
			strings.Contains(string(out), "invalid argument to Int64N")) {
			t.Errorf("%s: no panic: %v\n%s", n, err, out)
		}
	}
}

// TestOptionsSurvive: extreme values of the options a neutral option may set (the whitelist of
// srvOptsSameBut) make calls fail at most. A panic on a connection's goroutine ends the test's process.
func TestOptionsSurvive(t *testing.T) {
	policy := func(d time.Duration, p bool) grpc.ServerOption {
		return grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{MinTime: d, PermitWithoutStream: p})
	}
	for _, c := range []struct {
		n string
		o grpc.ServerOption
	}{
		{"none", grpc.EmptyServerOption{}}, {"age10", age(10)},
		{"streams0", grpc.MaxConcurrentStreams(0)}, {"streams1", grpc.MaxConcurrentStreams(1)}, {"streamsMax", grpc.MaxConcurrentStreams(math.MaxUint32)},
		{"recvMin", grpc.MaxRecvMsgSize(math.MinInt)}, {"recvMax", grpc.MaxRecvMsgSize(math.MaxInt)},
		{"sendMin", grpc.MaxSendMsgSize(math.MinInt)}, {"sendMax", grpc.MaxSendMsgSize(math.MaxInt)},
		{"policyMin", policy(math.MinInt64, false)}, {"policyMax", policy(math.MaxInt64, false)}, {"policyMaxPermit", policy(math.MaxInt64, true)},
		{"windowMin", grpc.InitialWindowSize(math.MinInt32)}, {"windowMax", grpc.InitialWindowSize(math.MaxInt32)},
		{"connWindowMin", grpc.InitialConnWindowSize(math.MinInt32)}, {"connWindowMax", grpc.InitialConnWindowSize(math.MaxInt32)},
		{"staticMin", grpc.StaticStreamWindowSize(math.MinInt32)}, {"staticMax", grpc.StaticStreamWindowSize(math.MaxInt32)},
		{"staticConnMin", grpc.StaticConnWindowSize(math.MinInt32)}, {"staticConnMax", grpc.StaticConnWindowSize(math.MaxInt32)},
		{"shared", grpc.SharedWriteBuffer(true)}, {"wait", grpc.WaitForHandlers(true)},
		{"timeoutMin", grpc.ConnectionTimeout(math.MinInt64)}, {"timeout0", grpc.ConnectionTimeout(0)}, {"timeoutMax", grpc.ConnectionTimeout(math.MaxInt64)},
		{"headers0", grpc.MaxHeaderListSize(0)}, {"headersMax", grpc.MaxHeaderListSize(math.MaxUint32)},
		{"table0", grpc.HeaderTableSize(0)}, {"tableMax", grpc.HeaderTableSize(math.MaxUint32)},
		{"workers1", grpc.NumStreamWorkers(1)}, {"workers100k", grpc.NumStreamWorkers(100_000)},
	} {
		t.Logf("%s: %d of 3 calls succeeded", c.n, serve(t, c.o))
	}
}
