// Package unknownknownfield shows why a request's unknown fields must be what protobuf-go's decoder leaves
// (`ufWire`, Proof/google_golang_org/protobuf/proto/UfWire.lean): etcd's server marshals the request it is
// called with into a raft entry and applies what the entry decodes to. Marshal appends the unknown bytes as
// they are, so bytes that encode one of the message's own fields, set with SetUnknown, make the entry decode
// to another request. The decoder never leaves such bytes. The server's methods are not called here, only
// Marshal and Unmarshal as they use them (processInternalRaftRequestOnce, applyEntryNormal).
package unknownknownfield

import (
	"bytes"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

func lenField(n protowire.Number, b []byte) []byte {
	return protowire.AppendBytes(protowire.AppendTag(nil, n, protowire.BytesType), b)
}

func enc(t *testing.T, m proto.Message) []byte {
	t.Helper()
	b, err := proto.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// throughEntry is what a proposed request becomes when its entry is applied.
func throughEntry(t *testing.T, r *pb.InternalRaftRequest) *pb.InternalRaftRequest {
	t.Helper()
	out := new(pb.InternalRaftRequest)
	if err := proto.Unmarshal(enc(t, r), out); err != nil {
		t.Fatal(err)
	}
	return out
}

func TestPut(t *testing.T) {
	r := &pb.PutRequest{Key: []byte("a"), Value: []byte("v")}
	r.ProtoReflect().SetUnknown(lenField(1, []byte("b")))
	got := throughEntry(t, &pb.InternalRaftRequest{Put: r}).Put
	if string(r.Key) != "a" || string(got.Key) != "b" || string(got.Value) != "v" {
		t.Fatalf("proposed a put of %q, applied a put of %q=%q; expected \"b\"=\"v\"", r.Key, got.Key, got.Value)
	}
}

func TestDeleteRange(t *testing.T) {
	r := &pb.DeleteRangeRequest{Key: []byte("a")}
	r.ProtoReflect().SetUnknown(append(lenField(1, []byte("b")), lenField(2, []byte("z"))...))
	got := throughEntry(t, &pb.InternalRaftRequest{DeleteRange: r}).DeleteRange
	if string(got.Key) != "b" || string(got.RangeEnd) != "z" || r.RangeEnd != nil {
		t.Fatalf("applied a delete of [%q, %q); expected [\"b\", \"z\")", got.Key, got.RangeEnd)
	}
}

func putOp(k string) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte(k)}}}
}

// A transaction's own unknown bytes add an operation; a comparison's or an operation's change it.
func TestTxn(t *testing.T) {
	r := &pb.TxnRequest{Success: []*pb.RequestOp{putOp("a")}}
	r.ProtoReflect().SetUnknown(lenField(2, enc(t, putOp("b"))))
	got := throughEntry(t, &pb.InternalRaftRequest{Txn: r}).Txn
	if len(got.Success) != 2 || string(got.Success[1].GetRequestPut().Key) != "b" {
		t.Errorf("top level: applied %v; expected a second put, of \"b\"", got)
	}

	c := &pb.Compare{Key: []byte("a")}
	c.ProtoReflect().SetUnknown(lenField(3, []byte("b")))
	op := putOp("a")
	op.GetRequestPut().ProtoReflect().SetUnknown(lenField(1, []byte("b")))
	got = throughEntry(t, &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{c}, Success: []*pb.RequestOp{op}}}).Txn
	if string(got.Compare[0].Key) != "b" || string(got.Success[0].GetRequestPut().Key) != "b" {
		t.Errorf("nested: applied %v; expected key \"b\" in both", got)
	}
}

// The two cases the fact allows: a field number the message does not have, and a known number at a wire type
// its field does not take. Both stay unknown, and the request is unchanged. A decoded request never has a
// field of its own among its unknown bytes.
func TestAllowed(t *testing.T) {
	other := lenField(1000, []byte("x"))
	wrongType := protowire.AppendVarint(protowire.AppendTag(nil, 1, protowire.VarintType), 7)
	for _, u := range [][]byte{other, wrongType} {
		r := &pb.PutRequest{Key: []byte("a"), Value: []byte("v")}
		r.ProtoReflect().SetUnknown(u)
		got := throughEntry(t, &pb.InternalRaftRequest{Put: r}).Put
		if string(got.Key) != "a" || string(got.Value) != "v" || !bytes.Equal(got.ProtoReflect().GetUnknown(), u) {
			t.Errorf("unknown bytes %x: applied %v", u, got)
		}
	}

	var r pb.PutRequest
	if err := proto.Unmarshal(append(append(lenField(1, []byte("a")), wrongType...), lenField(1, []byte("b"))...), &r); err != nil {
		t.Fatal(err)
	}
	if string(r.Key) != "b" || !bytes.Equal(r.ProtoReflect().GetUnknown(), wrongType) {
		t.Errorf("decoded key %q, unknown bytes %x", r.Key, r.ProtoReflect().GetUnknown())
	}
}
