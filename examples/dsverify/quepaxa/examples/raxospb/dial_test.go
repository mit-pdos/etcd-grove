package raxospb

// The evidence for the trust-boundary axiom EtcdGrove.grpc.Dial.wp_proof
// (Proof/google_golang_org/grpc/Dial.lean), under the conditions QuePaxa calls grpc.Dial
// (replica/src/server.go, setupgRPC: grpc.Dial(IP + ":" + RECORDERPORT, grpc.WithInsecure()), the
// address a canonical IPv4 address and a port, with no server necessarily listening yet). Run against
// grpc-go v1.84.0 (go test) and against this repository's model of it (models/grpc:
// `models/grpc/gomodel.py examples/dsverify/quepaxa test ./examples/raxospb -run TestDial`):
//
//   - TestDialNoServer: Dial returns a nil error and a connection, without blocking, with nobody
//     listening at the target, for targets that begin with a digit; the target is kept
//     (Target()), and grpc resolves it through the passthrough scheme to itself
//     (CanonicalTarget() is "passthrough:///" + target);
//   - TestDialThenServe: a connection dialed before the server listens carries calls once a server
//     serves QuePaxa's Consensus service at the address (the call reaches the server's handler with
//     the request, and the reply comes back).

import (
	"context"
	"fmt"
	"net"
	"testing"
	"time"

	"google.golang.org/grpc"
	raxos "raxos/replica/src"
)

// freePort is a port nobody listens on at 127.0.0.1 now.
func freePort(t *testing.T) int {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	p := l.Addr().(*net.TCPAddr).Port
	l.Close()
	return p
}

func TestDialNoServer(t *testing.T) {
	targets := []string{fmt.Sprintf("127.0.0.1:%d", freePort(t)), "127.0.0.1:7627", "10.255.255.1:9",
		"1.2.3.4:65535", "127.0.0.1:1"}
	for _, target := range targets {
		start := time.Now()
		conn, err := grpc.Dial(target, grpc.WithInsecure())
		if err != nil || conn == nil {
			t.Fatalf("Dial(%q): %v, %v", target, conn, err)
		}
		if d := time.Since(start); d > 2*time.Second {
			t.Fatalf("Dial(%q) blocked for %v", target, d)
		}
		if conn.Target() != target {
			t.Fatalf("Dial(%q): Target() %q", target, conn.Target())
		}
		if ct := conn.CanonicalTarget(); ct != "passthrough:///"+target {
			t.Fatalf("Dial(%q): CanonicalTarget() %q", target, ct)
		}
		conn.Close()
	}
}

type echoRecorder struct {
	raxos.UnimplementedConsensusServer
}

func (echoRecorder) ESP(ctx context.Context, in *raxos.ProposerMessage) (*raxos.RecorderResponse, error) {
	return &raxos.RecorderResponse{S: in.S + 1}, nil
}

func TestDialThenServe(t *testing.T) {
	target := fmt.Sprintf("127.0.0.1:%d", freePort(t))
	conn, err := grpc.Dial(target, grpc.WithInsecure())
	if err != nil {
		t.Fatalf("Dial: %v", err)
	}
	defer conn.Close()
	l, err := net.Listen("tcp", target)
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	raxos.RegisterConsensusServer(s, echoRecorder{})
	go s.Serve(l)
	defer s.Stop()
	c := raxos.NewConsensusClient(conn)
	deadline := time.Now().Add(20 * time.Second)
	for {
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		r, err := c.ESP(ctx, &raxos.ProposerMessage{S: 41})
		cancel()
		if err == nil {
			if r.S != 42 {
				t.Fatalf("ESP: S %d", r.S)
			}
			return
		}
		if time.Now().After(deadline) {
			t.Fatalf("ESP never succeeded: %v", err)
		}
		time.Sleep(100 * time.Millisecond)
	}
}
