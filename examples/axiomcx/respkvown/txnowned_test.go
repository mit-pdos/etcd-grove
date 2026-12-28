package respkvown

// Evidence for the fields of a decoded `*pb.TxnResponse` that its receiver owns (#102 item 14): `client.txnRespMsgK`
// and `client.opRespMsgK` (Proof/go_etcd_io/etcd/client/v3/InvKVConn.lean), under the axiom `pbTxnResponseT_reg`
// (PerTypeKVReplies.lean). etcd's client/v3/leasing writes them: the reply's Succeeded (kv.go, acquire), an inner
// reply's Header (kv.go, put, get, delete; txn.go, serverTxn), and, in an inner get's reply, which becomes its cache
// entry, Kvs, Count and a key-value's Version, ModRevision and Value (cache.go, Update and delete).
//   - TestTxnReplyOwnedFields decodes with grpc's proto codec and with protobuf-go itself, checks that no two of the
//     decoded objects (messages, oneof wrappers, slices' backing arrays and byte slices, up to their capacity) overlap
//     each other or the wire buffer, then writes every owned field and slice cell, spare capacity included, while
//     another goroutine reads the wire buffer. Run it under -race.
//   - TestClientTxnReplyOwnedNoRace does the same writes on replies from clientv3 over a real connection, while other
//     calls run (grpc.EnableTracing must stay false: with it grpc keeps the reply, examples/k8s/etcd3/kvsown_test.go,
//     TestTracingRace).
//   - TestAliasControl checks that the overlap check sees an aliasing decode.

import (
	"bytes"
	"context"
	"fmt"
	"net"
	"sync"
	"testing"
	"unsafe"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/grpc/mem"
	"google.golang.org/protobuf/proto"
)

// ownedTxnResp has get arms with several key-values (the slice grows, so it has spare capacity), one, and none, a
// key-value with an empty value, a put arm with and without a previous key-value, a delete arm and a nested transaction.
func ownedTxnResp() *pb.TxnResponse {
	get := func(n int) *pb.ResponseOp {
		r := &pb.RangeResponse{Header: hdr(), More: n > 1, Count: int64(n)}
		for i := 0; i < n; i++ {
			r.Kvs = append(r.Kvs, kv("ns/", i))
			r.Kvs[i].Lease = int64(100 + i)
		}
		if n > 2 {
			r.Kvs[2].Value = nil
		}
		return &pb.ResponseOp{Response: &pb.ResponseOp_ResponseRange{ResponseRange: r}}
	}
	put := func(p *pb.PutResponse) *pb.ResponseOp {
		return &pb.ResponseOp{Response: &pb.ResponseOp_ResponsePut{ResponsePut: p}}
	}
	ops := func() []*pb.ResponseOp {
		return []*pb.ResponseOp{get(5), get(1), get(0), put(putResp("ns/")), put(&pb.PutResponse{Header: hdr()}),
			{Response: &pb.ResponseOp_ResponseDeleteRange{ResponseDeleteRange: delResp("ns/")}}}
	}
	inner := &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: ops()}
	return &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: append(ops(),
		&pb.ResponseOp{Response: &pb.ResponseOp_ResponseTxn{ResponseTxn: inner}})}
}

type region struct {
	what string
	span
}

func objOf[T any](what string, p *T) region {
	lo := uintptr(unsafe.Pointer(p))
	return region{what, span{lo, lo + unsafe.Sizeof(*p)}}
}

func sliceOf[T any](what string, s []T) region {
	if cap(s) == 0 {
		return region{what, span{}}
	}
	lo := uintptr(unsafe.Pointer(unsafe.SliceData(s)))
	return region{what, span{lo, lo + uintptr(cap(s))*unsafe.Sizeof(s[0:1][0])}}
}

func kvRegions(k *mvccpb.KeyValue) []region {
	return []region{objOf("KeyValue", k), sliceOf("Key", k.Key), sliceOf("Value", k.Value)}
}

// regions lists the memory of every object the reply reaches.
func regions(x *pb.TxnResponse) []region {
	rs := []region{objOf("TxnResponse", x), objOf("Header", x.Header), sliceOf("Responses", x.Responses)}
	for _, op := range x.Responses {
		rs = append(rs, objOf("ResponseOp", op))
		switch w := op.Response.(type) {
		case *pb.ResponseOp_ResponseRange:
			r := w.ResponseRange
			rs = append(rs, objOf("wrapper", w), objOf("RangeResponse", r), objOf("Header", r.Header), sliceOf("Kvs", r.Kvs))
			for _, k := range r.Kvs {
				rs = append(rs, kvRegions(k)...)
			}
		case *pb.ResponseOp_ResponsePut:
			r := w.ResponsePut
			rs = append(rs, objOf("wrapper", w), objOf("PutResponse", r), objOf("Header", r.Header))
			if r.PrevKv != nil {
				rs = append(rs, kvRegions(r.PrevKv)...)
			}
		case *pb.ResponseOp_ResponseDeleteRange:
			r := w.ResponseDeleteRange
			rs = append(rs, objOf("wrapper", w), objOf("DeleteRangeResponse", r), objOf("Header", r.Header), sliceOf("PrevKvs", r.PrevKvs))
			for _, k := range r.PrevKvs {
				rs = append(rs, kvRegions(k)...)
			}
		case *pb.ResponseOp_ResponseTxn:
			rs = append(rs, objOf("wrapper", w))
			rs = append(rs, regions(w.ResponseTxn)...)
		default:
			panic(fmt.Sprintf("regions: %T", w))
		}
	}
	return rs
}

// overlapIn describes two overlapping regions, or returns "".
func overlapIn(rs []region) string {
	for i, a := range rs {
		for _, b := range rs[:i] {
			if a.overlaps(b.span) {
				return a.what + " overlaps " + b.what
			}
		}
	}
	return ""
}

// writeOwned writes every field and slice cell that txnRespMsgK gives as owned (Succeeded of the outer reply only).
// It returns how many spare cells of a Kvs slice it wrote.
func writeOwned(x *pb.TxnResponse, outer bool) (spare int) {
	h := &pb.ResponseHeader{Revision: 99}
	if outer {
		x.Succeeded = !x.Succeeded
	} else {
		x.Header = h
	}
	for _, op := range x.Responses {
		switch w := op.Response.(type) {
		case *pb.ResponseOp_ResponseRange:
			r := w.ResponseRange
			for _, k := range r.Kvs {
				for s := k.Key[len(k.Key):cap(k.Key)]; len(s) > 0; s = s[1:] {
					s[0] = 'Y'
				}
				k.Key = []byte("new")
				k.CreateRevision, k.ModRevision, k.Version, k.Lease = 91, 92, 93, 94
				k.Value = []byte("written")
			}
			for i := range r.Kvs {
				r.Kvs[i] = &mvccpb.KeyValue{Key: []byte("cell")}
			}
			for s := r.Kvs[len(r.Kvs):cap(r.Kvs)]; len(s) > 0; s = s[1:] {
				s[0] = &mvccpb.KeyValue{Key: []byte("spare")}
				spare++
			}
			r.Kvs = append(r.Kvs, &mvccpb.KeyValue{Key: []byte("appended")})
			r.Header, r.More, r.Count = h, !r.More, 95
		case *pb.ResponseOp_ResponsePut:
			w.ResponsePut.Header = h
		case *pb.ResponseOp_ResponseDeleteRange:
			w.ResponseDeleteRange.Header = h
		case *pb.ResponseOp_ResponseTxn:
			spare += writeOwned(w.ResponseTxn, false)
		}
	}
	return spare
}

func TestTxnReplyOwnedFields(t *testing.T) {
	orig := ownedTxnResp()
	wire, err := proto.Marshal(orig)
	if err != nil {
		t.Fatal(err)
	}
	wireCopy := bytes.Clone(wire)
	codec := encoding.GetCodecV2(gproto.Name)
	for _, tc := range []struct {
		name   string
		decode func(*pb.TxnResponse) error
	}{
		{"protobuf", func(m *pb.TxnResponse) error { return proto.Unmarshal(wire, m) }},
		{"grpc", func(m *pb.TxnResponse) error { return codec.Unmarshal(mem.BufferSlice{mem.SliceBuffer(wire)}, m) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d, other := new(pb.TxnResponse), new(pb.TxnResponse)
			for _, m := range []*pb.TxnResponse{d, other} {
				if err := tc.decode(m); err != nil {
					t.Fatal(err)
				}
				if !proto.Equal(m, orig) {
					t.Fatal("decode differs from the original")
				}
			}
			if ks := d.Responses[2].GetResponseRange().Kvs; ks != nil {
				t.Fatalf("an empty Kvs is not nil: len %d cap %d", len(ks), cap(ks))
			}
			all := append([]region{sliceOf("wire buffer", wire)}, regions(d)...)
			if s := overlapIn(append(all, regions(other)...)); s != "" {
				t.Fatal(s)
			}
			stop, started := make(chan struct{}), make(chan struct{})
			var wg sync.WaitGroup
			wg.Add(1)
			go func() { // holds and reads the buffer while the reply is written
				defer wg.Done()
				for first := true; ; first = false {
					if !bytes.Equal(wire, wireCopy) {
						t.Error("a write to the reply changed the wire buffer")
						return
					}
					if first {
						close(started)
					}
					select {
					case <-stop:
						return
					default:
					}
				}
			}()
			<-started
			spare := writeOwned(d, true)
			close(stop)
			wg.Wait()
			if spare == 0 {
				t.Fatal("no Kvs slice had spare capacity")
			}
			if !bytes.Equal(wire, wireCopy) || !proto.Equal(other, orig) {
				t.Fatal("a write to the reply reached the wire buffer or another decode")
			}
			again := new(pb.TxnResponse)
			if err := tc.decode(again); err != nil {
				t.Fatal(err)
			}
			if !proto.Equal(again, orig) {
				t.Fatal("a write to the reply changed a later decode")
			}
		})
	}
}

// TestAliasControl: overlapIn finds a value that points into the buffer, and one key-value held twice.
func TestAliasControl(t *testing.T) {
	wire, err := proto.Marshal(ownedTxnResp())
	if err != nil {
		t.Fatal(err)
	}
	d := new(pb.TxnResponse)
	if err := proto.Unmarshal(wire, d); err != nil {
		t.Fatal(err)
	}
	kvs := d.Responses[0].GetResponseRange().Kvs
	old := kvs[1].Value
	kvs[1].Value = wire[3:5]
	if overlapIn(append([]region{sliceOf("wire buffer", wire)}, regions(d)...)) == "" {
		t.Fatal("a value aliasing the buffer was not found")
	}
	kvs[1].Value = old
	kvs[1] = kvs[0]
	if overlapIn(regions(d)) == "" {
		t.Fatal("a shared key-value was not found")
	}
}

func TestClientTxnReplyOwnedNoRace(t *testing.T) {
	if grpc.EnableTracing {
		t.Fatal("grpc.EnableTracing must be false")
	}
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	pb.RegisterKVServer(s, &sharedKV{x: ownedTxnResp()})
	go s.Serve(lis)
	t.Cleanup(s.Stop)
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{lis.Addr().String()}, Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cli.Close() })
	want := ownedTxnResp()
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 50; i++ {
				tr, err := cli.Txn(context.Background()).Then(clientv3.OpGet("ns/k0")).Commit()
				if err != nil {
					t.Error(err)
					return
				}
				if !proto.Equal((*pb.TxnResponse)(tr), want) {
					t.Error("another call's write reached this reply")
					return
				}
				writeOwned((*pb.TxnResponse)(tr), true)
			}
		}()
	}
	wg.Wait()
}
