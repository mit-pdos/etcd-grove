package raxospb

// The evidence for notes/quepaxa-plain-plan.md §9, "Marshal failures of the Consensus messages": a
// Consensus message whose proto3 string holds invalid UTF-8 fails proto.Marshal, in either direction,
// without a panic, and the client's ClientConn.Invoke returns a gRPC status error of code Internal
// ("grpc: error while marshaling: ..."), which grpcInvokerOk's error disjunct admits
// (Proof/google_golang_org/grpc/InvGrpc.lean). Run against grpc-go v1.84.0 (go test) and against this
// repository's model of it (`models/grpc/gomodel.py examples/dsverify/quepaxa test ./examples/raxospb
// -run TestMarshalFail`):
//
//   - TestMarshalFailRequest: a request that fails to marshal (DecideRequest.Ids, FetchBatches) is
//     never sent: the handler does not run, and the call returns Internal;
//   - TestMarshalFailReply: a reply that fails to marshal on the server (RecorderResponse.F.Ids, ESP)
//     makes the server answer the call with Internal, and the server goes on serving (a later call
//     with a valid reply succeeds).

import (
	"context"
	"net"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	raxos "raxos/replica/src"
)

type badReplier struct {
	raxos.UnimplementedConsensusServer
	fetches atomic.Int64
}

// ESP replies with an invalid UTF-8 batch id when the step is odd, a valid reply otherwise.
func (*badReplier) ESP(ctx context.Context, in *raxos.ProposerMessage) (*raxos.RecorderResponse, error) {
	if in.S%2 == 1 {
		return &raxos.RecorderResponse{S: in.S, F: &raxos.RecorderResponse_Proposal{Ids: []string{"\xff"}}}, nil
	}
	return &raxos.RecorderResponse{S: in.S}, nil
}

func (b *badReplier) FetchBatches(ctx context.Context, in *raxos.DecideRequest) (*raxos.DecideResponse, error) {
	b.fetches.Add(1)
	return &raxos.DecideResponse{}, nil
}

func serveBad(t *testing.T) (*badReplier, raxos.ConsensusClient, func()) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	b := &badReplier{}
	raxos.RegisterConsensusServer(s, b)
	go s.Serve(l)
	conn, err := grpc.Dial(l.Addr().String(), grpc.WithInsecure())
	if err != nil {
		t.Fatal(err)
	}
	return b, raxos.NewConsensusClient(conn), func() { conn.Close(); s.Stop() }
}

func wantMarshalErr(t *testing.T, what string, err error) {
	t.Helper()
	st, ok := status.FromError(err)
	if err == nil || !ok || st.Code() != codes.Internal ||
		!strings.Contains(st.Message(), "grpc: error while marshaling") {
		t.Fatalf("%s: %v; want an Internal status error while marshaling", what, err)
	}
}

func TestMarshalFailRequest(t *testing.T) {
	b, c, stop := serveBad(t)
	defer stop()
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	_, err := c.FetchBatches(ctx, &raxos.DecideRequest{Ids: []string{"ok", "\xc3\x28"}})
	wantMarshalErr(t, "FetchBatches with an invalid UTF-8 id", err)
	if _, err := c.FetchBatches(ctx, &raxos.DecideRequest{Ids: []string{"ok"}}); err != nil {
		t.Fatalf("FetchBatches with a valid id: %v", err)
	}
	if n := b.fetches.Load(); n != 1 {
		t.Fatalf("the handler ran %d times; want once (the invalid request is never sent)", n)
	}
}

func TestMarshalFailReply(t *testing.T) {
	_, c, stop := serveBad(t)
	defer stop()
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	for i := 0; i < 3; i++ {
		_, err := c.ESP(ctx, &raxos.ProposerMessage{S: 1})
		wantMarshalErr(t, "ESP with an invalid UTF-8 reply", err)
		r, err := c.ESP(ctx, &raxos.ProposerMessage{S: 2})
		if err != nil || r.S != 2 {
			t.Fatalf("ESP with a valid reply after a failed one: %v, %v", r, err)
		}
	}
}
