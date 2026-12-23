// Package respkvown is the evidence for the owned key-values of the KV service's decoded replies
// (#100, 2026-12-19): the `recvOwn` of the registered reply models `pbRangeResponseT`,
// `pbPutResponseT`, `pbDeleteRangeResponseT` and `pbTxnResponseT`
// (Proof/go_etcd_io/etcd/client/v3/PerTypeKV.lean, PerTypeKVRest.lean; the models' texts in
// InvKVConn.lean) gives the receiver every decoded `*mvccpb.KeyValue`'s `Key` field (`Kvs[i]`,
// `PrevKv`, `PrevKvs[i]`, and those of a transaction's `ResponseOp`s at every depth), as
// client/v3/namespace's `unprefix*Response` writes it (`resp.Kvs[i].Key = resp.Kvs[i].Key[len(pfx):]`).
//
// What this shows of grpc's proto codec (grpc v1.84.0 `encoding/proto`, protobuf-go v1.36.12), the
// codec etcd's client decodes its replies with:
//   - TestCodecDecodesFresh: every decoded KeyValue is its own allocation, and neither its key's nor
//     its value's bytes (up to their capacity) overlap the wire buffer or another decoded KeyValue's
//     bytes; writing every decoded key (its bytes, its spare capacity and its field) changes neither the wire bytes, nor a second decode of
//     them, nor any other KeyValue.
//   - TestClientKVKeysOwnedNoRace: end to end, through clientv3 over a real grpc connection to a
//     server that hands out the same reply objects to every call, the caller (raw, and through
//     namespace.NewKV, which writes the keys itself) writes the decoded keys while other calls run;
//     run under -race, nothing else touches them (grpc.EnableTracing must stay false, as for the
//     owned Kvs cells: examples/k8s/etcd3/kvsown_test.go, TestTracingRace).
//
// Tests only, no Goose project.
package respkvown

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
	"go.etcd.io/etcd/client/v3/namespace"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/protobuf/proto"
)

func kv(pfx string, i int) *mvccpb.KeyValue {
	return &mvccpb.KeyValue{Key: []byte(fmt.Sprintf("%sk%d", pfx, i)), Value: []byte(fmt.Sprintf("v%d", i)),
		CreateRevision: 2, ModRevision: 3, Version: 1}
}

func hdr() *pb.ResponseHeader { return &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 7, RaftTerm: 1} }

func rangeResp(pfx string) *pb.RangeResponse {
	return &pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv(pfx, 0), kv(pfx, 1), kv(pfx, 2)}, Count: 3}
}

func putResp(pfx string) *pb.PutResponse { return &pb.PutResponse{Header: hdr(), PrevKv: kv(pfx, 9)} }

func delResp(pfx string) *pb.DeleteRangeResponse {
	return &pb.DeleteRangeResponse{Header: hdr(), Deleted: 2, PrevKvs: []*mvccpb.KeyValue{kv(pfx, 4), kv(pfx, 5)}}
}

func txnResp(pfx string) *pb.TxnResponse {
	inner := &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: []*pb.ResponseOp{
		{Response: &pb.ResponseOp_ResponseRange{ResponseRange: rangeResp(pfx)}}}}
	return &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: []*pb.ResponseOp{
		{Response: &pb.ResponseOp_ResponseRange{ResponseRange: rangeResp(pfx)}},
		{Response: &pb.ResponseOp_ResponsePut{ResponsePut: putResp(pfx)}},
		{Response: &pb.ResponseOp_ResponseDeleteRange{ResponseDeleteRange: delResp(pfx)}},
		{Response: &pb.ResponseOp_ResponseTxn{ResponseTxn: inner}},
	}}
}

// kvsOf lists every KeyValue a reply holds, at every depth of a transaction.
func kvsOf(m proto.Message) []*mvccpb.KeyValue {
	switch r := m.(type) {
	case *pb.RangeResponse:
		return append([]*mvccpb.KeyValue(nil), r.Kvs...)
	case *pb.PutResponse:
		if r.PrevKv == nil {
			return nil
		}
		return []*mvccpb.KeyValue{r.PrevKv}
	case *pb.DeleteRangeResponse:
		return append([]*mvccpb.KeyValue(nil), r.PrevKvs...)
	case *pb.TxnResponse:
		var out []*mvccpb.KeyValue
		for _, op := range r.Responses {
			switch x := op.Response.(type) {
			case *pb.ResponseOp_ResponseRange:
				out = append(out, kvsOf(x.ResponseRange)...)
			case *pb.ResponseOp_ResponsePut:
				out = append(out, kvsOf(x.ResponsePut)...)
			case *pb.ResponseOp_ResponseDeleteRange:
				out = append(out, kvsOf(x.ResponseDeleteRange)...)
			case *pb.ResponseOp_ResponseTxn:
				out = append(out, kvsOf(x.ResponseTxn)...)
			}
		}
		return out
	}
	panic(fmt.Sprintf("kvsOf: %T", m))
}

type span struct{ lo, hi uintptr }

func spanOf(b []byte) span {
	if cap(b) == 0 {
		return span{}
	}
	lo := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	return span{lo, lo + uintptr(cap(b))}
}

func (s span) overlaps(t span) bool { return s.lo < t.hi && t.lo < s.hi && s.hi != 0 && t.hi != 0 }

func TestCodecDecodesFresh(t *testing.T) {
	codec := encoding.GetCodecV2(gproto.Name)
	for _, tc := range []struct {
		name string
		orig proto.Message
		mk   func() proto.Message
	}{
		{"Range", rangeResp("ns/"), func() proto.Message { return new(pb.RangeResponse) }},
		{"Put", putResp("ns/"), func() proto.Message { return new(pb.PutResponse) }},
		{"DeleteRange", delResp("ns/"), func() proto.Message { return new(pb.DeleteRangeResponse) }},
		{"Txn", txnResp("ns/"), func() proto.Message { return new(pb.TxnResponse) }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			data, err := codec.Marshal(tc.orig)
			if err != nil {
				t.Fatal(err)
			}
			wire := data.Materialize()
			wireCopy := bytes.Clone(wire)
			// grpc's own path: Unmarshal of the BufferSlice (it decodes from a pooled copy, then frees it)
			d1 := tc.mk()
			if err := codec.Unmarshal(data, d1); err != nil {
				t.Fatal(err)
			}
			// protobuf-go's path on a buffer this test keeps: the bytes the decoder actually read
			d2 := tc.mk()
			if err := proto.Unmarshal(wire, d2); err != nil {
				t.Fatal(err)
			}
			if !proto.Equal(d1, tc.orig) || !proto.Equal(d2, tc.orig) {
				t.Fatalf("decode differs from the original")
			}
			wireSpan := spanOf(wire)
			for _, d := range []proto.Message{d1, d2} {
				kvs := kvsOf(d)
				if len(kvs) != len(kvsOf(tc.orig)) {
					t.Fatalf("decoded %d key-values, want %d", len(kvs), len(kvsOf(tc.orig)))
				}
				seen := map[*mvccpb.KeyValue]bool{}
				var spans []span
				for _, k := range kvs {
					if seen[k] {
						t.Fatalf("a KeyValue is shared within one decode")
					}
					seen[k] = true
					for _, s := range []span{spanOf(k.Key), spanOf(k.Value)} {
						if s.overlaps(wireSpan) {
							t.Fatalf("decoded bytes alias the wire buffer")
						}
						for _, o := range spans {
							if s.overlaps(o) {
								t.Fatalf("two decoded byte fields share memory")
							}
						}
						spans = append(spans, s)
					}
				}
			}
			for _, k := range kvsOf(d1) {
				if seen := kvsOf(d2); len(seen) > 0 {
					for _, k2 := range seen {
						if k == k2 || spanOf(k.Key).overlaps(spanOf(k2.Key)) {
							t.Fatalf("two decodes share a KeyValue or a key")
						}
					}
				}
			}
			// the receiver writes every decoded key: its bytes, then its field (namespace's unprefix)
			for _, d := range []proto.Message{d1, d2} {
				for _, k := range kvsOf(d) {
					// its spare capacity (`client.kvIsK`'s `ownSliceCap`; #102 item 8: client/v3/mirror's
					// SyncBase appends to the last key of a page), all of it
					for spare := k.Key[len(k.Key):cap(k.Key)]; len(spare) > 0; spare = spare[1:] {
						spare[0] = 'Y'
					}
					for i := range k.Key {
						k.Key[i] = 'X'
					}
					k.Key = k.Key[len("ns/"):]
				}
			}
			if !bytes.Equal(wire, wireCopy) {
				t.Fatalf("writing the decoded keys changed the wire bytes")
			}
			d3 := tc.mk()
			if err := proto.Unmarshal(wire, d3); err != nil {
				t.Fatal(err)
			}
			if !proto.Equal(d3, tc.orig) {
				t.Fatalf("writing the decoded keys changed a later decode")
			}
			for _, k := range kvsOf(d1) {
				if len(k.Key) != 2 || k.Key[0] != 'X' || k.Value[0] != 'v' {
					t.Fatalf("a write to one key-value reached another: %q %q", k.Key, k.Value)
				}
			}
		})
	}
}

// sharedKV hands every call the same reply objects (a server that keeps its replies).
type sharedKV struct {
	pb.UnimplementedKVServer
	r *pb.RangeResponse
	p *pb.PutResponse
	d *pb.DeleteRangeResponse
	x *pb.TxnResponse
}

func (s *sharedKV) Range(context.Context, *pb.RangeRequest) (*pb.RangeResponse, error) { return s.r, nil }
func (s *sharedKV) Put(context.Context, *pb.PutRequest) (*pb.PutResponse, error)       { return s.p, nil }
func (s *sharedKV) DeleteRange(context.Context, *pb.DeleteRangeRequest) (*pb.DeleteRangeResponse, error) {
	return s.d, nil
}
func (s *sharedKV) Txn(context.Context, *pb.TxnRequest) (*pb.TxnResponse, error) { return s.x, nil }

func TestClientKVKeysOwnedNoRace(t *testing.T) {
	if grpc.EnableTracing {
		t.Fatal("grpc.EnableTracing must be false")
	}
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer()
	pb.RegisterKVServer(s, &sharedKV{r: rangeResp("ns/"), p: putResp("ns/"), d: delResp("ns/"), x: txnResp("ns/")})
	go s.Serve(lis)
	t.Cleanup(s.Stop)
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{lis.Addr().String()}, Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { cli.Close() })
	ctx := context.Background()
	nkv := namespace.NewKV(cli.KV, "ns/")
	write := func(kvs []*mvccpb.KeyValue) {
		for _, k := range kvs {
			_ = append(k.Key, 0) // mirror.SyncBase's next start key (#102 item 8)
			for i := range k.Key {
				k.Key[i] = 'X'
			}
			k.Key = k.Key[1:]
		}
	}
	check := func(kvs []*mvccpb.KeyValue, n int) {
		if len(kvs) != n {
			t.Errorf("got %d key-values, want %d", len(kvs), n)
		}
		for _, k := range kvs {
			if len(k.Key) != 2 || k.Key[0] != 'k' {
				t.Errorf("namespace's key %q: another call's write reached it", k.Key)
			}
		}
	}
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 50; i++ {
				gr, err := cli.Get(ctx, "ns/k0")
				if err != nil {
					t.Error(err)
					return
				}
				write(gr.Kvs)
				pr, err := cli.Put(ctx, "ns/k9", "v", clientv3.WithPrevKV())
				if err != nil {
					t.Error(err)
					return
				}
				write([]*mvccpb.KeyValue{pr.PrevKv})
				dr, err := cli.Delete(ctx, "ns/k4", clientv3.WithPrevKV())
				if err != nil {
					t.Error(err)
					return
				}
				write(dr.PrevKvs)
				tr, err := cli.Txn(ctx).Then(clientv3.OpGet("ns/k0")).Commit()
				if err != nil {
					t.Error(err)
					return
				}
				write(kvsOf((*pb.TxnResponse)(tr)))
				// through namespace, which writes the keys itself (unprefix*Response)
				ngr, err := nkv.Get(ctx, "k0")
				if err != nil {
					t.Error(err)
					return
				}
				check(ngr.Kvs, 3)
				npr, err := nkv.Put(ctx, "k9", "v", clientv3.WithPrevKV())
				if err != nil {
					t.Error(err)
					return
				}
				check([]*mvccpb.KeyValue{npr.PrevKv}, 1)
				ndr, err := nkv.Delete(ctx, "k4", clientv3.WithPrevKV())
				if err != nil {
					t.Error(err)
					return
				}
				check(ndr.PrevKvs, 2)
				ntr, err := nkv.Txn(ctx).Then(clientv3.OpGet("k0")).Commit()
				if err != nil {
					t.Error(err)
					return
				}
				check(kvsOf((*pb.TxnResponse)(ntr)), 3+1+2+3)
			}
		}()
	}
	wg.Wait()
}
