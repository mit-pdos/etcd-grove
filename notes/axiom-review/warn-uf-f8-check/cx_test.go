package cx

import (
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
	"go.etcd.io/etcd/server/v3/etcdserver/txn"
	"go.uber.org/zap"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// A truncated varint tag: ConsumeTag returns n < 0, b[n:] panics.
var bad = protoreflect.RawFields{0x80}

func warnFailed(r *pb.InternalRaftRequest) {
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

// F8: ClusterMemberAttrSet with a non-nil MemberAttributes whose Name is "" and ClientUrls nil.
// internalRaftRequestIs p rq with rq.clusterMemberAttrSet = some {memberID 1, name [], clientURLs []}
// (memberAttrSetIs: a != null, Name ↦□ "", ClientUrls ↦□ nil, nil ↦*□ []), every other field none.
// irrUfIs p rq with c.clusterMemberAttrSet = some {memberID 1, memberAttributes := none, uf := []}:
// irrOfC c = rq (name/clientURLs are getD [] of none), irrUfValid c (no Attributes level is listed),
// irrUfRo: optUfRo .. q none = True leaves the Attributes' unknown fields unconstrained.
func attrReq(uf protoreflect.RawFields) *pb.InternalRaftRequest {
	a := &membershippb.Attributes{}
	if uf != nil {
		a.ProtoReflect().SetUnknown(uf)
	}
	return &pb.InternalRaftRequest{ClusterMemberAttrSet: &membershippb.ClusterMemberAttrSetRequest{Member_ID: 1, MemberAttributes: a}}
}

func TestF8MemberAttrsFailed(t *testing.T) { warnFailed(attrReq(bad)) }

func TestF8MemberAttrsExpensive(t *testing.T) {
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), &pb.InternalRaftStringer{Request: attrReq(bad)}, nil, nil)
}

// Wire type 6 at the Attributes level: marshalUnknown's explicit panic arm.
func TestF8MemberAttrsWT6(t *testing.T) { warnFailed(attrReq(protoreflect.RawFields{0x0e})) }

// Control: the same request with well-formed (or no) unknown fields in Attributes does not panic.
func TestF8Control(t *testing.T) {
	warnFailed(attrReq(nil))
	warnFailed(attrReq(protoreflect.RawFields{0xf8, 0x01, 0x05})) // field 31 varint 5
	t.Log("ok")
}

// ufWire ⊆ what marshalUnknown accepts: groups (wt 3) with a denormalized end tag, nested 10001 deep,
// non-minimal inner tags, a non-minimal length prefix, all at the request's top level.
func TestUfWireAccepted(t *testing.T) {
	var b []byte
	// field 20, group, body: inner tag for field 1 varint written non-minimally (0x88 0x00), value 7,
	// end tag for 20 (20*8+4 = 164 -> 0xa4 0x01) denormalized as 0xa4 0x81 0x00.
	b = append(b, 0xa3, 0x01, 0x88, 0x00, 0x07, 0xa4, 0x81, 0x00)
	// field 21, LEN, length 2 written non-minimally (0x82 0x00), body "hi"
	b = append(b, 0xaa, 0x01, 0x82, 0x00, 'h', 'i')
	// field 22, 10001 nested groups of field 1
	b = append(b, 0xb3, 0x01)
	for i := 0; i < 10000; i++ {
		b = append(b, 0x0b)
	}
	for i := 0; i < 10000; i++ {
		b = append(b, 0x0c)
	}
	b = append(b, 0xb4, 0x01)
	r := &pb.InternalRaftRequest{}
	r.ProtoReflect().SetUnknown(protoreflect.RawFields(b))
	warnFailed(r)
	t.Log("ok")
}
