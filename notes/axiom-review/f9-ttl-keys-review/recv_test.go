package ttlrecv

// Review s11r9 (grpc lead 11, #81): F9's restated leaseTTLRespMsg, as `recv`, claims the decoded
// reply's Keys slice cells and each key's bytes read-only forever (ks ↦*□ ss ∗ [∗list] s ↦*□ k).
// These tests run the real path: server with etcd's codec (v3rpc/codec.go: golang/protobuf's
// proto.Marshal), client with grpc-go v1.84.0's default codec (codecV2: buffer pool,
// MaterializeToBuffer, proto.Unmarshal, buf.Free), protobuf-go v1.36.12, etcd's generated
// LeaseTimeToLiveResponse. They check that a decoded reply's key bytes and Keys cells are never
// written again by grpc/protobuf while many more replies (small and above grpc's pooling
// threshold) are received on the same connection, concurrently, and that they alias neither each
// other nor what the out struct held before the call.

import (
	"bytes"
	"context"
	"fmt"
	"net"
	"sync"
	"sync/atomic"
	"testing"
	"unsafe"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

// etcd's server codec, verbatim (v3rpc/codec.go, minus the metrics).
type codec struct{}

func (c *codec) Marshal(v any) ([]byte, error)      { return protov1.Marshal(v.(protov1.Message)) }
func (c *codec) Unmarshal(data []byte, v any) error { return protov1.Unmarshal(data, v.(protov1.Message)) }
func (c *codec) String() string                     { return "proto" }

type srv struct {
	pb.UnimplementedLeaseServer
	ttl func(r *pb.LeaseTimeToLiveRequest) *pb.LeaseTimeToLiveResponse
}

func (s *srv) LeaseTimeToLive(ctx context.Context, r *pb.LeaseTimeToLiveRequest) (*pb.LeaseTimeToLiveResponse, error) {
	return s.ttl(r), nil
}

func serve(t *testing.T, s *srv) (*grpc.ClientConn, pb.LeaseClient, func()) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(&codec{})) //nolint:staticcheck // as etcd's v3rpc.Server
	pb.RegisterLeaseServer(gs, s)
	go gs.Serve(lis)
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	return cc, pb.NewLeaseClient(cc), func() { cc.Close(); gs.Stop() }
}

// keysFor(id): key j of reply id is len(sizes[j]) bytes of value byte(id*7+j).
var sizes = []int{1, 16, 300, 5000, 70000}

func keysFor(id int64) [][]byte {
	ks := make([][]byte, len(sizes))
	for j, n := range sizes {
		ks[j] = bytes.Repeat([]byte{byte(id*7 + int64(j))}, n)
	}
	return ks
}

func span(b []byte) (uintptr, uintptr) {
	if cap(b) == 0 {
		return 0, 0
	}
	p := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	return p, p + uintptr(cap(b))
}

func overlap(a, b []byte) bool {
	a0, a1 := span(a)
	b0, b1 := span(b)
	return a0 != a1 && b0 != b1 && a0 < b1 && b0 < a1
}

func checkReply(r *pb.LeaseTimeToLiveResponse, id int64) error {
	want := keysFor(id)
	if r.ID != id || len(r.Keys) != len(want) {
		return fmt.Errorf("reply %d: ID %d, %d keys", id, r.ID, len(r.Keys))
	}
	for j := range want {
		if !bytes.Equal(r.Keys[j], want[j]) {
			return fmt.Errorf("reply %d key %d changed", id, j)
		}
	}
	return nil
}

// Q1: decoded keys stay as decoded while 4 goroutines receive 4000 more replies on the same
// connection, and a reader goroutine keeps reading the saved replies (under -race, a write by
// grpc/protobuf to the saved Keys cells or bytes would be reported).
func TestRecvKeysStable(t *testing.T) {
	var served atomic.Int64
	s := &srv{ttl: func(r *pb.LeaseTimeToLiveRequest) *pb.LeaseTimeToLiveResponse {
		served.Add(1)
		return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{Revision: 1}, ID: r.ID, Keys: keysFor(r.ID)}
	}}
	_, cl, stop := serve(t, s)
	defer stop()

	const saved = 50
	keep := make([]*pb.LeaseTimeToLiveResponse, saved)
	for i := 0; i < saved; i++ {
		r, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: int64(i), Keys: true})
		if err != nil {
			t.Fatal(err)
		}
		if err := checkReply(r, int64(i)); err != nil {
			t.Fatal(err)
		}
		keep[i] = r
	}
	// no two saved replies share key memory
	for a := 0; a < saved; a++ {
		for b := a + 1; b < saved; b++ {
			for _, x := range keep[a].Keys {
				for _, y := range keep[b].Keys {
					if overlap(x, y) {
						t.Fatalf("replies %d and %d share key memory", a, b)
					}
				}
			}
		}
	}
	var done atomic.Bool
	var rerr atomic.Value
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { // reader of the saved replies, concurrent with further receives
		defer wg.Done()
		for !done.Load() {
			for i, r := range keep {
				if err := checkReply(r, int64(i)); err != nil {
					rerr.Store(err)
					return
				}
			}
		}
	}()
	var cwg sync.WaitGroup
	for g := 0; g < 4; g++ {
		cwg.Add(1)
		go func(g int) {
			defer cwg.Done()
			for i := 0; i < 1000; i++ {
				id := int64(1000 + g*1000 + i)
				r, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: id, Keys: true})
				if err != nil {
					rerr.Store(err)
					return
				}
				if err := checkReply(r, id); err != nil {
					rerr.Store(err)
					return
				}
			}
		}(g)
	}
	cwg.Wait()
	done.Store(true)
	wg.Wait()
	if e := rerr.Load(); e != nil {
		t.Fatal(e)
	}
	for i, r := range keep {
		if err := checkReply(r, int64(i)); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("served %d replies; %d saved replies unchanged, pairwise disjoint", served.Load(), saved)
}

// Q1, the `Rep.own out` path (a retry decodes into the reply a failed attempt left): decoding into
// a reply that already holds Keys writes neither the old outer array nor the old key bytes, and
// the new Keys alias neither.
func TestRecvIntoOwnedReply(t *testing.T) {
	s := &srv{ttl: func(r *pb.LeaseTimeToLiveRequest) *pb.LeaseTimeToLiveResponse {
		return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: r.ID, Keys: keysFor(r.ID)}
	}}
	cc, _, stop := serve(t, s)
	defer stop()
	for i := 0; i < 200; i++ {
		oldKey := bytes.Repeat([]byte{0xAA}, 70000)
		oldOuter := make([][]byte, 8, 64)
		oldOuter[0] = oldKey
		out := &pb.LeaseTimeToLiveResponse{ID: -1, Keys: oldOuter}
		id := int64(i)
		if err := cc.Invoke(context.Background(), "/etcdserverpb.Lease/LeaseTimeToLive",
			&pb.LeaseTimeToLiveRequest{ID: id, Keys: true}, out); err != nil {
			t.Fatal(err)
		}
		if err := checkReply(out, id); err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(oldKey, bytes.Repeat([]byte{0xAA}, 70000)) || &oldOuter[0][0] != &oldKey[0] {
			t.Fatal("old Keys or key bytes written by decode")
		}
		for j := 1; j < 8; j++ {
			if oldOuter[j] != nil {
				t.Fatal("old outer array written by decode")
			}
		}
		if unsafe.SliceData(out.Keys) == unsafe.SliceData(oldOuter) {
			t.Fatal("decoded Keys reuse the old outer array")
		}
		for _, k := range out.Keys {
			if overlap(k, oldKey) {
				t.Fatal("decoded key aliases the old key")
			}
		}
	}
}

// Q3: nil Keys and empty keys. A nil Keys decodes as nil; an empty key (nil or []byte{}) is
// sent and decodes as a non-nil zero-length slice (protobuf's emptyBuf[:], shared, no bytes).
func TestRecvNilAndEmptyKeys(t *testing.T) {
	var mode atomic.Int64
	s := &srv{ttl: func(r *pb.LeaseTimeToLiveRequest) *pb.LeaseTimeToLiveResponse {
		switch mode.Load() {
		case 0:
			return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: 1}
		default:
			return &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: 2, Keys: [][]byte{{}, nil, []byte("k")}}
		}
	}}
	_, cl, stop := serve(t, s)
	defer stop()
	r, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 1})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("nil Keys decodes as: Keys==nil %v len %d", r.Keys == nil, len(r.Keys))
	mode.Store(1)
	r, err = cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 2})
	if err != nil {
		t.Fatal(err)
	}
	for j, k := range r.Keys {
		t.Logf("key %d: nil %v len %d cap %d", j, k == nil, len(k), cap(k))
	}
	if len(r.Keys) != 3 || len(r.Keys[0]) != 0 || len(r.Keys[1]) != 0 || string(r.Keys[2]) != "k" {
		t.Fatalf("unexpected decode %q", r.Keys)
	}
}

// Q1, the server half of the same claim (`send` read-only after the handler returns): the
// handler keeps READING its returned keys after returning, concurrently with grpc's marshal;
// under -race a write by grpc/etcd's codec to them would be reported (reads alone race-free).
func TestSendKeysOnlyRead(t *testing.T) {
	var done atomic.Bool
	var bad atomic.Bool
	var wg sync.WaitGroup
	s := &srv{ttl: func(r *pb.LeaseTimeToLiveRequest) *pb.LeaseTimeToLiveResponse {
		ks := keysFor(r.ID)
		resp := &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: r.ID, Keys: ks}
		wg.Add(1)
		go func() {
			defer wg.Done()
			want := keysFor(r.ID)
			for i := 0; i < 50 && !done.Load(); i++ {
				for j := range ks {
					if !bytes.Equal(ks[j], want[j]) {
						bad.Store(true)
					}
				}
			}
		}()
		return resp
	}}
	_, cl, stop := serve(t, s)
	defer stop()
	for i := 0; i < 500; i++ {
		if _, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: int64(i)}); err != nil {
			t.Fatal(err)
		}
	}
	done.Store(true)
	wg.Wait()
	if bad.Load() {
		t.Fatal("server keys changed after the handler returned")
	}
}
