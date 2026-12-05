package txn_test

import (
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/etcdserver/txn"
	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// Malformed unknown-field bytes: a truncated varint tag (ConsumeTag returns n < 0).
var bad = protoreflect.RawFields{0x80}

func warnFailedU(r *pb.InternalRaftRequest) {
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

// Default branch (no redacted kind set): as.Request.String() -> prototext with EmitUnknown.
// internalRaftRequestIs p rq holds with rq every field none / ID 0 (all listed fields zero).
func TestUnknownTop(t *testing.T) {
	r := &pb.InternalRaftRequest{}
	r.ProtoReflect().SetUnknown(bad)
	warnFailedU(r)
}

// Default branch, a set request kind (Range) whose own unknown fields are malformed.
func TestUnknownRange(t *testing.T) {
	rr := &pb.RangeRequest{Key: []byte("k")}
	rr.ProtoReflect().SetUnknown(bad)
	warnFailedU(&pb.InternalRaftRequest{Range: rr})
}

// Redacted branch (LeaseGrant): Header.String() formats the header with its unknown fields.
func TestUnknownHeaderLeaseGrant(t *testing.T) {
	h := &pb.RequestHeader{ID: 1}
	h.ProtoReflect().SetUnknown(bad)
	warnFailedU(&pb.InternalRaftRequest{Header: h, LeaseGrant: &pb.LeaseGrantRequest{TTL: 5, ID: 7}})
}

// Redacted Txn branch: a Compare with a non-Value target goes to c.String(); its unknown fields.
func TestUnknownCompareInTxn(t *testing.T) {
	c := &pb.Compare{Key: []byte("k"), TargetUnion: &pb.Compare_Version{Version: 1}}
	c.ProtoReflect().SetUnknown(bad)
	warnFailedU(&pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{c}}})
}

// WarnOfExpensiveRequest, d negative so the slow path always runs.
func TestUnknownTopExpensive(t *testing.T) {
	r := &pb.InternalRaftRequest{}
	r.ProtoReflect().SetUnknown(bad)
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

// Wire type 6 (invalid): the explicit panic arm of marshalUnknown.
func TestUnknownWireType6(t *testing.T) {
	r := &pb.InternalRaftRequest{}
	r.ProtoReflect().SetUnknown(protoreflect.RawFields{0x0e})
	warnFailedU(r)
}

// Control: decoding never yields such bytes (Unmarshal rejects them), so etcd's dispatch is safe.
func TestUnmarshalRejects(t *testing.T) {
	var r pb.InternalRaftRequest
	if err := proto.Unmarshal([]byte{0x80}, &r); err == nil {
		t.Fatal("unmarshal accepted malformed bytes")
	}
	// A well-formed unknown field (number 2, varint 5) is kept and formats fine.
	if err := proto.Unmarshal([]byte{0x10, 0x05}, &r); err != nil {
		t.Fatal(err)
	}
	t.Logf("unknown kept: %v", r.ProtoReflect().GetUnknown())
	warnFailedU(&r)
}

// Reply side: proto.Size of a reply with malformed unknown fields does not panic.
func TestSizeMalformedUnknownReply(t *testing.T) {
	resp := &pb.PutResponse{Header: &pb.ResponseHeader{}}
	resp.ProtoReflect().SetUnknown(bad)
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: &pb.InternalRaftRequest{Put: &pb.PutRequest{Key: []byte("k")}}}, resp, nil)
}
