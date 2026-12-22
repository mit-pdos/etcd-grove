package codec

import (
	"bytes"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/grpc/mem"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

// grpc's server codec decodes into a fresh struct; check the result does not alias the
// receive buffer (so later buffer reuse cannot change a "frozen" request) at every level.
func TestNoAlias(t *testing.T) {
	c := encoding.GetCodecV2(gproto.Name)
	uf := protowire.AppendVarint(protowire.AppendTag(nil, 77, protowire.BytesType), 3)
	uf = append(uf, 'u', 'u', 'u')
	put := &pb.PutRequest{Key: []byte("kkkk"), Value: []byte("vvvv")}
	put.ProtoReflect().SetUnknown(uf)
	txn := &pb.TxnRequest{
		Compare: []*pb.Compare{{Key: []byte("cccc"), TargetUnion: &pb.Compare_Value{Value: []byte("xxxx")}}},
		Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestPut{RequestPut: put}}},
	}
	wire, err := proto.Marshal(txn)
	if err != nil {
		t.Fatal(err)
	}
	buf := append([]byte(nil), wire...)
	got := &pb.TxnRequest{}
	if err := c.Unmarshal(mem.BufferSlice{mem.SliceBuffer(buf)}, got); err != nil {
		t.Fatal(err)
	}
	before := got.String()
	for i := range buf {
		buf[i] = 0xAA
	}
	after := got.String()
	if before != after {
		t.Fatalf("aliasing: %q vs %q", before, after)
	}
	p := got.Success[0].GetRequestPut()
	if !bytes.Equal(p.Key, []byte("kkkk")) || !bytes.Equal(p.ProtoReflect().GetUnknown(), uf) {
		t.Fatalf("changed")
	}
	t.Logf("no aliasing: %s", after)
}
