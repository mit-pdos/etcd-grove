package raxospb

// The evidence for pbRecorderResponseT.recvOwn (notes/quepaxa-plain-plan.md §8, "The shared-reply
// load, option (b)"): after ClientConn.Invoke returns, the reply it decoded into (`out`, allocated by
// the caller: the generated stub's `new(RecorderResponse)`) is the caller's alone, protobuf's runtime
// fields (`state`, `sizeCache`) included; grpc keeps no reference to it. The proposer relies on this
// when it copies a reply by value (replica/src/proposer.go:509, `append(responsesArray, *r)`). Run
// under the race detector against grpc-go v1.84.0 (`go test -race`) and against this repository's
// model of it (`models/grpc/gomodel.py examples/dsverify/quepaxa test -race ./examples/raxospb -run
// TestReplyCopy`):
//
//   - TestReplyCopy: for each of many ESP calls, the reply is copied by value as proposer.go:509 does,
//     the instant the stub returns, and then the original and the copy are marshaled and sized
//     concurrently (proto.Marshal stores into the runtime fields: `sizeCache`, and `state`'s message
//     info on first use); no data race is reported, and the copy marshals to the original's bytes.

import (
	"bytes"
	"context"
	"net"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/protobuf/proto"
	raxos "raxos/replica/src"
)

type copyReplier struct {
	raxos.UnimplementedConsensusServer
}

func (*copyReplier) ESP(ctx context.Context, in *raxos.ProposerMessage) (*raxos.RecorderResponse, error) {
	return &raxos.RecorderResponse{
		S: in.S,
		F: &raxos.RecorderResponse_Proposal{Priority: in.S + 7, Ids: []string{"a", "bb"}},
		M: &raxos.RecorderResponse_Proposal{Priority: in.S + 3, Ids: []string{"c"}},
	}, nil
}

func TestReplyCopy(t *testing.T) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	raxos.RegisterConsensusServer(s, &copyReplier{})
	go s.Serve(l)
	defer s.Stop()
	conn, err := grpc.Dial(l.Addr().String(), grpc.WithInsecure())
	if err != nil {
		t.Fatal(err)
	}
	defer conn.Close()
	c := raxos.NewConsensusClient(conn)
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()

	// Concurrent calls on one connection, as the proposer's goroutines make them (one per peer).
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				S := int64(g*1000 + i)
				r, err := c.ESP(ctx, &raxos.ProposerMessage{S: S})
				if err != nil {
					t.Errorf("ESP: %v", err)
					return
				}
				cp := *r // proposer.go:509's copy, right after the call returns
				var bo, bc []byte
				var eo, ec error
				var so, sc int
				var w sync.WaitGroup
				w.Add(2)
				go func() { defer w.Done(); bo, eo = proto.Marshal(r); so = proto.Size(r) }()
				go func() { defer w.Done(); bc, ec = proto.Marshal(&cp); sc = proto.Size(&cp) }()
				w.Wait()
				if eo != nil || ec != nil || !bytes.Equal(bo, bc) || so != sc || cp.S != S ||
					cp.F.Priority != S+7 || cp.M.Priority != S+3 {
					t.Errorf("copy differs: %v %v %x %x %d %d %v", eo, ec, bo, bc, so, sc, &cp)
					return
				}
			}
		}(g)
	}
	wg.Wait()
}
