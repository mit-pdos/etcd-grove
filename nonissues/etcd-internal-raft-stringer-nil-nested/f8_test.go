package txn_test

import (
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
	"go.etcd.io/etcd/server/v3/etcdserver/txn"
	"go.uber.org/zap"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// #81 F8 (grpc lead 10 s10g's check of F7's fix): a present level that the content c of apply.irrUfIs says is
// absent. ClusterMemberAttrSet with a non-nil MemberAttributes whose Name is "" and ClientUrls nil:
// internalRaftRequestIs p rq with rq.clusterMemberAttrSet = some {memberID 1, name [], clientURLs []}
// (memberAttrSetIs: a != null, Name ↦□ "", ClientUrls ↦□ nil), every other field none; irrUfIs p rq with
// c.clusterMemberAttrSet = some {memberID 1, memberAttributes := none, uf := []}: irrOfC c = rq (name/clientURLs
// are getD [] of none), irrUfValid c, and, before the F8 fix, irrUfRo's optUfRo .. q none = True left the
// Attributes' unknown fields unconstrained. Since the fix optUfRo .. q none = ⌜q = null⌝ excludes this c.

func warnFailedF8(r *pb.InternalRaftRequest) {
	txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, nil)
}

func attrReqF8(uf protoreflect.RawFields) *pb.InternalRaftRequest {
	a := &membershippb.Attributes{}
	if uf != nil {
		a.ProtoReflect().SetUnknown(uf)
	}
	return &pb.InternalRaftRequest{ClusterMemberAttrSet: &membershippb.ClusterMemberAttrSetRequest{Member_ID: 1, MemberAttributes: a}}
}

// A truncated varint tag at the Attributes level: prototext's marshalUnknown, b[n:] with n < 0.
func TestF8MemberAttrsFailed(t *testing.T) { warnFailedF8(attrReqF8(protoreflect.RawFields{0x80})) }

func TestF8MemberAttrsExpensive(t *testing.T) {
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(),
		&pb.InternalRaftStringer{Request: attrReqF8(protoreflect.RawFields{0x80})}, nil, nil)
}

// Wire type 6 at the Attributes level: marshalUnknown's explicit panic arm.
func TestF8MemberAttrsWT6(t *testing.T) { warnFailedF8(attrReqF8(protoreflect.RawFields{0x0e})) }

// Control: the same request with no, or well-formed, unknown fields in Attributes does not panic.
func TestF8Control(t *testing.T) {
	warnFailedF8(attrReqF8(nil))
	warnFailedF8(attrReqF8(protoreflect.RawFields{0xf8, 0x01, 0x05})) // field 31 varint 5
	t.Log("ok")
}
