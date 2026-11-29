package n1b4pinrereview

// Why the two constraints on unknown fields are load-bearing, and what is left: a heap whose
// unknown fields hold a record of a declared field (or invalid bytes) does not round-trip.
// (1) A permission (ownPermW owns its unknown fields): excluded by ufWire permSchema since the fix.
// (2) Any message the predicates do NOT own the unknown fields of (InternalRaftRequest,
//     RangeRequest, Compare, ...): not excluded by the statement; only SetUnknown/reflection can
//     put such bytes there, which no translated code calls and no spec gives (condition C1).

import (
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

func roundTripModels(t *testing.T, h *pb.InternalRaftRequest) (before, after string, err error) {
	t.Helper()
	before, _ = irrModelNoUF(h)
	bs, err := proto.Marshal(h)
	if err != nil {
		return before, "", err
	}
	d := &pb.InternalRaftRequest{}
	if err := proto.Unmarshal(bs, d); err != nil {
		return before, "", err
	}
	after, _ = irrModelNoUF(d)
	return before, after, nil
}

// irrModel without the ufWire conjunct (the pre-fix ownPermW).
func irrModelNoUF(r *pb.InternalRaftRequest) (string, bool) {
	save := ufWireCheck
	ufWireCheck = false
	defer func() { ufWireCheck = save }()
	return irrModel(r)
}

func TestUnknownFieldsLoadBearing(t *testing.T) {
	keyRec := protowire.AppendBytes(protowire.AppendTag(nil, 2, protowire.BytesType), []byte("hidden"))

	p := &authpb.Permission{Key: []byte("k")}
	p.ProtoReflect().SetUnknown(keyRec)
	if ufWire(permSchema, keyRec) == nil {
		t.Fatal("ufWire should refuse a declared (2, LEN) record")
	}
	b, a, err := roundTripModels(t, &pb.InternalRaftRequest{AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Perm: p}})
	t.Logf("(1) permission, unknown (2,LEN): before %s\n    after  %s (err %v)", b, a, err)
	if err != nil || a == b {
		t.Fatal("expected the decoded key to change")
	}
	p2 := &authpb.Permission{}
	p2.ProtoReflect().SetUnknown([]byte{0xff})
	_, _, err = roundTripModels(t, &pb.InternalRaftRequest{AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Perm: p2}})
	t.Logf("(1) permission, unknown 0xff: Unmarshal err %v", err)
	if err == nil {
		t.Fatal("expected a decode error")
	}

	r := &pb.RangeRequest{Key: []byte("k")}
	r.ProtoReflect().SetUnknown(protowire.AppendBytes(protowire.AppendTag(nil, 1, protowire.BytesType), []byte("other")))
	b, a, err = roundTripModels(t, &pb.InternalRaftRequest{Range: r})
	t.Logf("(2) RangeRequest, unknown (1,LEN): before %s\n    after  %s (err %v)", b, a, err)
	if err != nil || a == b {
		t.Fatal("expected the decoded key to change")
	}
}
