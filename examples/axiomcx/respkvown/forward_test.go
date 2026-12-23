package respkvown

import (
	"bytes"
	"context"
	"reflect"
	"runtime"
	"sync"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/proxy/grpcproxy"
	"google.golang.org/grpc"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/grpc/mem"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

// replyConn replaces unary transport. The generated KV client allocates the
// destination and the registered gRPC codec decodes a single retained buffer
// (grpc v1.84.0, encoding/proto/proto.go:85-96, mem/buffer_slice.go:105-109).
type replyConn struct {
	grpc.ClientConnInterface
	wire []byte
	dst  proto.Message
}

func (c *replyConn) Invoke(_ context.Context, _ string, _, dst any, _ ...grpc.CallOption) error {
	c.dst = dst.(proto.Message)
	return encoding.GetCodecV2(gproto.Name).Unmarshal(mem.BufferSlice{mem.SliceBuffer(c.wire)}, dst)
}

// replyGraph enumerates the generated structs (including oneof wrappers)
// and the full capacities of repeated fields, bytes and unknown fields.
// Each struct's interval includes its own runtime cells. The descriptor
// stored in state, unlike the cell containing its address, can be shared.
func replyGraph(root proto.Message) (levels []proto.Message, storage []span) {
	var walk func(reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			walk(v.Elem())
		case reflect.Pointer:
			if v.IsNil() {
				return
			}
			storage = append(storage, span{v.Pointer(), v.Pointer() + v.Elem().Type().Size()})
			if m, ok := v.Interface().(proto.Message); ok {
				levels = append(levels, m)
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := range v.NumField() {
				f := v.Type().Field(i)
				if f.IsExported() || f.Name == "unknownFields" {
					walk(v.Field(i))
				}
			}
		case reflect.Slice:
			if v.Cap() > 0 {
				storage = append(storage, span{v.Pointer(), v.Pointer() + uintptr(v.Cap())*v.Type().Elem().Size()})
			}
			if v.Type().Elem().Kind() != reflect.Uint8 {
				for i := range v.Len() {
					walk(v.Index(i))
				}
			}
		}
	}
	walk(reflect.ValueOf(root))
	return levels, storage
}

// TestProxyForwardsDecodedReply exercises the frozen alternative to the
// writable keys tested in TestCodecDecodesFresh. The proxy can return the
// decoded pointer unchanged. Protobuf's atomic runtime caches may change
// during concurrent sends, while the entire wire content stays fixed.
func TestProxyForwardsDecodedReply(t *testing.T) {
	ctx := context.Background()
	codec := encoding.GetCodecV2(gproto.Name)
	rangeReq := &pb.RangeRequest{Key: []byte("ns/k0"), RangeEnd: []byte("ns/k3")}
	putReq := &pb.PutRequest{Key: []byte("ns/k9"), Value: []byte("v"), PrevKv: true}
	delReq := &pb.DeleteRangeRequest{Key: []byte("ns/k4"), RangeEnd: []byte("ns/k6"), PrevKv: true}
	// Keep only the nested range, as in noRangeCopies.
	txn := txnResp("ns/")
	txn.Responses = txn.Responses[1:]
	inner := &pb.TxnRequest{Success: []*pb.RequestOp{
		{Request: &pb.RequestOp_RequestRange{RequestRange: rangeReq}},
	}}
	txnReq := &pb.TxnRequest{Success: []*pb.RequestOp{
		{Request: &pb.RequestOp_RequestPut{RequestPut: putReq}},
		{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: delReq}},
		{Request: &pb.RequestOp_RequestTxn{RequestTxn: inner}},
	}}
	for _, tc := range []struct {
		name string
		src  proto.Message
		call func(pb.KVServer) (proto.Message, error)
	}{
		{"Range", rangeResp("ns/"), func(s pb.KVServer) (proto.Message, error) {
			return s.Range(ctx, rangeReq)
		}},
		{"Put", putResp("ns/"), func(s pb.KVServer) (proto.Message, error) {
			return s.Put(ctx, putReq)
		}},
		{"DeleteRange", delResp("ns/"), func(s pb.KVServer) (proto.Message, error) {
			return s.DeleteRange(ctx, delReq)
		}},
		{"Txn", txn, func(s pb.KVServer) (proto.Message, error) {
			return s.Txn(ctx, txnReq)
		}},
		{"Compact", &pb.CompactionResponse{Header: hdr()}, func(s pb.KVServer) (proto.Message, error) {
			return s.Compact(ctx, &pb.CompactionRequest{Revision: 3})
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src, _ := replyGraph(tc.src)
			for i, m := range src {
				uf := protowire.AppendTag(nil, 9000, protowire.VarintType)
				m.ProtoReflect().SetUnknown(protowire.AppendVarint(uf, uint64(i+1)))
			}
			data, err := codec.Marshal(tc.src)
			if err != nil {
				t.Fatal(err)
			}
			want := data.Materialize()
			data.Free()
			conn := &replyConn{wire: bytes.Clone(want)}
			kv := clientv3.NewKVFromKVClient(pb.NewKVClient(conn), nil)
			s, _ := grpcproxy.NewKvProxy(&clientv3.Client{KV: kv})
			var replies []proto.Message
			seen := []span{spanOf(conn.wire)}
			for range 2 {
				reply, err := tc.call(s)
				if err != nil {
					t.Fatal(err)
				}
				if reply != conn.dst {
					t.Fatal("proxy did not return the decoded pointer")
				}
				replies = append(replies, reply)
				levels, storage := replyGraph(reply)
				for _, a := range storage {
					for _, b := range seen {
						if a.overlaps(b) {
							t.Fatalf("aliased reply storage: %v and %v", a, b)
						}
					}
					seen = append(seen, a)
				}
				if len(levels) != len(src) {
					t.Fatal("reply differs from source")
				}
				for i, m := range levels {
					v := reflect.ValueOf(m).Elem()
					// Inspect before ProtoReflect can initialize a nested state.
					if !bytes.Equal(v.FieldByName("unknownFields").Bytes(), src[i].ProtoReflect().GetUnknown()) ||
						v.FieldByName("sizeCache").Int() != 0 {
						t.Fatalf("unexpected hidden fields at level %d (%T)", i, m)
					}
				}
			}
			clear(conn.wire)
			// grpc sizes first, then marshals with UseCachedSize. These
			// fixtures have no maps and their unknown tags are canonical.
			var wg sync.WaitGroup
			for range 4 {
				wg.Go(func() {
					data, err := codec.Marshal(replies[0])
					if err != nil {
						t.Error(err)
						return
					}
					defer data.Free()
					if !bytes.Equal(data.Materialize(), want) || !proto.Equal(replies[0], tc.src) {
						t.Error("forwarding changed the encoded reply")
					}
				})
			}
			wg.Wait()
			for j, reply := range replies {
				levels, _ := replyGraph(reply)
				for i, m := range levels {
					// protobuf-go v1.36.12 internal/impl/encode.go:113-128.
					var expected int64
					if j == 0 {
						expected = int64(proto.Size(src[i]) + 1)
					}
					v := reflect.ValueOf(m).Elem()
					if !bytes.Equal(m.ProtoReflect().GetUnknown(), src[i].ProtoReflect().GetUnknown()) ||
						v.FieldByName("state").IsZero() {
						t.Fatalf("unexpected reflected state at level %d (%T)", i, m)
					}
					if got := v.FieldByName("sizeCache").Int(); got != expected {
						t.Fatalf("decode %d level %d (%T) sizeCache = %d, want %d", j, i, m, got, expected)
					}
				}
				if !proto.Equal(tc.src, reply) {
					t.Fatalf("forwarding changed decode %d", j)
				}
			}
			runtime.KeepAlive(conn.wire)
		})
	}
}
