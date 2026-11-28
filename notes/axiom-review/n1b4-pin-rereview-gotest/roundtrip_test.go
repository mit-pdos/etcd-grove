package n1b4pinrereview

// Questions 1-2: for heaps the Lean predicate holds of (irrModel ok), proto.Marshal then
// proto.Unmarshal (what pbutil.MustUnmarshalMessage calls) gives a heap of the SAME model; the
// encoding is non-empty when the header is set; every put's key and value fits in the encoding.

import (
	"bytes"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

var ends = [][]byte{nil, {0}, []byte("zz"), {0, 0}}

func compares() []*pb.Compare {
	var out []*pb.Compare
	targets := []pb.Compare_CompareTarget{pb.Compare_VERSION, pb.Compare_CREATE, pb.Compare_MOD,
		pb.Compare_VALUE, pb.Compare_LEASE}
	for _, tg := range targets {
		for _, re := range ends {
			for res := pb.Compare_EQUAL; res <= pb.Compare_NOT_EQUAL; res++ {
				// operand: nil union, zero wrapper, non-zero wrapper
				for k := 0; k < 3; k++ {
					c := &pb.Compare{Result: res, Target: tg, Key: []byte("k"), RangeEnd: re}
					var n int64
					var v []byte
					if k == 2 {
						n, v = -7, []byte("val")
					}
					if k == 1 {
						v = []byte{} // non-nil empty Value
					}
					if k > 0 {
						switch tg {
						case pb.Compare_VERSION:
							c.TargetUnion = &pb.Compare_Version{Version: n}
						case pb.Compare_CREATE:
							c.TargetUnion = &pb.Compare_CreateRevision{CreateRevision: n}
						case pb.Compare_MOD:
							c.TargetUnion = &pb.Compare_ModRevision{ModRevision: n}
						case pb.Compare_LEASE:
							c.TargetUnion = &pb.Compare_Lease{Lease: n}
						case pb.Compare_VALUE:
							c.TargetUnion = &pb.Compare_Value{Value: v}
						}
					}
					out = append(out, c)
				}
			}
		}
	}
	// a Value wrapper whose Value is nil
	out = append(out, &pb.Compare{Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{}})
	return out
}

func ops(depth int) []*pb.RequestOp {
	var out []*pb.RequestOp
	for _, re := range ends {
		out = append(out,
			&pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("a"), RangeEnd: re,
				Limit: 3, Revision: 9, SortOrder: 2, SortTarget: 4, Serializable: true, KeysOnly: true, CountOnly: true,
				MinModRevision: 1, MaxModRevision: 2, MinCreateRevision: 3, MaxCreateRevision: 4}}},
			&pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{Key: []byte("d"), RangeEnd: re, PrevKv: true}}})
	}
	out = append(out,
		&pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{}}},
		&pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{}}},
		&pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("p"), Value: []byte("vv"), Lease: 5, PrevKv: true, IgnoreValue: true, IgnoreLease: true}}},
		&pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{}}})
	if depth > 0 {
		out = append(out, &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{}}},
			&pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: &pb.TxnRequest{
				Compare: compares()[:7], Success: ops(depth - 1), Failure: ops(depth - 1)[:2]}}})
	}
	return out
}

// A valid unknown-field blob for authpb.Permission / UserAddOptions: declared numbers with a
// wire type their decoder does not take, undeclared numbers of every wire type, a deep group.
func validUF() []byte {
	var b []byte
	b = protowire.AppendTag(b, 1, protowire.BytesType) // permType as LEN: routed
	b = protowire.AppendBytes(b, []byte("x"))
	b = protowire.AppendTag(b, 2, protowire.VarintType) // key as varint: routed
	b = protowire.AppendVarint(b, 1<<63)
	b = protowire.AppendTag(b, 3, protowire.Fixed32Type)
	b = protowire.AppendFixed32(b, 7)
	b = protowire.AppendTag(b, 99, protowire.Fixed64Type)
	b = protowire.AppendFixed64(b, 7)
	b = protowire.AppendTag(b, 1<<29-1, protowire.BytesType)
	b = protowire.AppendBytes(b, []byte{1, 2, 3})
	b = append(b, nestedGroups(50, 7)...)
	return b
}

func nestedGroups(n int, num protowire.Number) []byte {
	var b []byte
	for i := 0; i < n; i++ {
		b = protowire.AppendTag(b, num, protowire.StartGroupType)
	}
	b = protowire.AppendTag(b, 1, protowire.VarintType)
	b = protowire.AppendVarint(b, 1)
	for i := 0; i < n; i++ {
		b = protowire.AppendTag(b, num, protowire.EndGroupType)
	}
	return b
}

func perm(uf []byte) *authpb.Permission {
	p := &authpb.Permission{PermType: authpb.Permission_READWRITE, Key: []byte("pk"), RangeEnd: []byte("pz")}
	if uf != nil {
		p.ProtoReflect().SetUnknown(uf)
	}
	return p
}

func heaps() []*pb.InternalRaftRequest {
	var hs []*pb.InternalRaftRequest
	hs = append(hs, &pb.InternalRaftRequest{})
	hs = append(hs, &pb.InternalRaftRequest{Header: &pb.RequestHeader{}}) // header set, all zero
	for _, re := range ends {
		hs = append(hs, &pb.InternalRaftRequest{ID: 3, Range: &pb.RangeRequest{Key: []byte("k"), RangeEnd: re, SortOrder: -1, SortTarget: 9}},
			&pb.InternalRaftRequest{DeleteRange: &pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: re}},
			&pb.InternalRaftRequest{AuthRoleRevokePermission: &pb.AuthRoleRevokePermissionRequest{Role: "r", Key: re, RangeEnd: re}})
	}
	for _, c := range compares() {
		hs = append(hs, &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{c}}})
	}
	hs = append(hs, &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: compares(), Success: ops(2), Failure: ops(1)}})
	hs = append(hs, &pb.InternalRaftRequest{Put: &pb.PutRequest{Key: []byte("k"), Value: bytes.Repeat([]byte("v"), 300)}})
	// every other field, at once (no oneof in Go: dispatch picks the first)
	all := &pb.InternalRaftRequest{
		ID: 1<<64 - 1, Header: &pb.RequestHeader{ID: 4, Username: "u", AuthRevision: 9},
		Range: &pb.RangeRequest{Key: []byte("a")}, Put: &pb.PutRequest{Key: []byte("b")},
		DeleteRange: &pb.DeleteRangeRequest{Key: []byte("c")}, Txn: &pb.TxnRequest{},
		Compaction: &pb.CompactionRequest{Revision: 5, Physical: true}, LeaseGrant: &pb.LeaseGrantRequest{ID: 1, TTL: 2},
		LeaseRevoke: &pb.LeaseRevokeRequest{ID: 3}, Alarm: &pb.AlarmRequest{Action: 1, Alarm: 2, MemberID: 3},
		LeaseCheckpoint: &pb.LeaseCheckpointRequest{Checkpoints: []*pb.LeaseCheckpoint{{ID: 1}, {}, {Remaining_TTL: 4}}},
		AuthEnable: &pb.AuthEnableRequest{}, AuthDisable: &pb.AuthDisableRequest{}, AuthStatus: &pb.AuthStatusRequest{},
		Authenticate: &pb.InternalAuthenticateRequest{Name: "n", Password: "p", SimpleToken: "t"},
		AuthUserAdd: &pb.AuthUserAddRequest{Name: "n", Password: "p", HashedPassword: "h", Options: &authpb.UserAddOptions{NoPassword: true}},
		AuthUserDelete: &pb.AuthUserDeleteRequest{Name: "d"}, AuthUserGet: &pb.AuthUserGetRequest{Name: "g"},
		AuthUserChangePassword: &pb.AuthUserChangePasswordRequest{Name: "c", Password: "p", HashedPassword: "h"},
		AuthUserGrantRole: &pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}, AuthUserRevokeRole: &pb.AuthUserRevokeRoleRequest{Name: "u", Role: "r"},
		AuthUserList: &pb.AuthUserListRequest{}, AuthRoleList: &pb.AuthRoleListRequest{},
		AuthRoleAdd: &pb.AuthRoleAddRequest{Name: "ra"}, AuthRoleDelete: &pb.AuthRoleDeleteRequest{Role: "rd"},
		AuthRoleGet: &pb.AuthRoleGetRequest{Role: "rg"},
		AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Name: "g", Perm: perm(validUF())},
		AuthRoleRevokePermission: &pb.AuthRoleRevokePermissionRequest{Role: "r", Key: []byte("k"), RangeEnd: []byte{0}},
		ClusterVersionSet: &membershippb.ClusterVersionSetRequest{Ver: "3.6.0"},
		ClusterMemberAttrSet: &membershippb.ClusterMemberAttrSetRequest{Member_ID: 7, MemberAttributes: &membershippb.Attributes{Name: "m", ClientUrls: []string{"a", ""}}},
		DowngradeInfoSet: &membershippb.DowngradeInfoSetRequest{Enabled: true, Ver: "3.5"},
		DowngradeVersionTest: &pb.DowngradeVersionTestRequest{},
	}
	hs = append(hs, all)
	// permission variants: nil Perm, no unknown fields, valid unknown fields, empty fields
	for _, p := range []*authpb.Permission{nil, perm(nil), perm(validUF()), {}, perm(nestedGroups(10001, 5))} {
		hs = append(hs, &pb.InternalRaftRequest{AuthRoleGrantPermission: &pb.AuthRoleGrantPermissionRequest{Name: "g", Perm: p}})
	}
	o := &authpb.UserAddOptions{}
	o.ProtoReflect().SetUnknown(validUF())
	hs = append(hs, &pb.InternalRaftRequest{AuthUserAdd: &pb.AuthUserAddRequest{Name: "n", Options: o}},
		&pb.InternalRaftRequest{AuthUserAdd: &pb.AuthUserAddRequest{Name: "n", Options: &authpb.UserAddOptions{}}})
	return hs
}

func TestRoundTrip(t *testing.T) {
	n := 0
	for i, h := range heaps() {
		m0, ok := irrModel(h)
		if !ok {
			t.Fatalf("heap %d: built to satisfy the predicate, but the mirror says no model: %s", i, m0)
		}
		if !irrDepthOk(h) {
			t.Fatalf("heap %d too deep", i)
		}
		bs, err := proto.Marshal(h)
		if err != nil {
			t.Fatalf("heap %d: Marshal: %v", i, err)
		}
		if h.Header != nil && len(bs) == 0 {
			t.Fatalf("heap %d: header set, empty encoding", i)
		}
		if !putsLe(len(bs), h) {
			t.Fatalf("heap %d: irrPutsLe fails", i)
		}
		d := &pb.InternalRaftRequest{}
		if err := proto.Unmarshal(bs, d); err != nil {
			t.Fatalf("heap %d: Unmarshal: %v", i, err)
		}
		m1, ok1 := irrModel(d)
		if !ok1 || m1 != m0 {
			t.Fatalf("heap %d: model changed\n  before %s\n  after  %s (ok=%v)", i, m0, m1, ok1)
		}
		n++
	}
	t.Logf("%d heaps: Marshal, Unmarshal, same model; header => non-empty; puts fit", n)
}

// Question 1's converse direction: two heaps with the SAME encoding have the same model (else
// one bytes string would decode to two models). The heaps that differ only where the wire has no
// bit: nil vs empty bytes (outside RangeEnds), nil union vs zero wrapper, Physical, nil Options.
func TestSameBytesSameModel(t *testing.T) {
	pairs := [][2]*pb.InternalRaftRequest{
		{{Put: &pb.PutRequest{Key: nil}}, {Put: &pb.PutRequest{Key: []byte{}}}},
		{{Txn: &pb.TxnRequest{Compare: []*pb.Compare{{Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: nil}}}}},
			{Txn: &pb.TxnRequest{Compare: []*pb.Compare{{Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: []byte{}}}}}}},
		{{AuthRoleRevokePermission: &pb.AuthRoleRevokePermissionRequest{Key: nil}},
			{AuthRoleRevokePermission: &pb.AuthRoleRevokePermissionRequest{Key: []byte{}}}},
		{{Txn: &pb.TxnRequest{Success: nil}}, {Txn: &pb.TxnRequest{Success: []*pb.RequestOp{}}}},
	}
	for i, p := range pairs {
		b0, _ := proto.Marshal(p[0])
		b1, _ := proto.Marshal(p[1])
		m0, _ := irrModel(p[0])
		m1, _ := irrModel(p[1])
		if bytes.Equal(b0, b1) != (m0 == m1) {
			t.Fatalf("pair %d: bytes equal %v, models equal %v\n %s\n %s", i, bytes.Equal(b0, b1), m0 == m1, m0, m1)
		}
	}
	// and the ones the wire does distinguish, the model may merge (decoding is a function of the
	// bytes; the model may forget): nil union vs zero wrapper, nil vs empty Header.
	a := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{{Target: pb.Compare_VERSION}}}}
	b := &pb.InternalRaftRequest{Txn: &pb.TxnRequest{Compare: []*pb.Compare{{Target: pb.Compare_VERSION, TargetUnion: &pb.Compare_Version{}}}}}
	ba, _ := proto.Marshal(a)
	bb, _ := proto.Marshal(b)
	ma, _ := irrModel(a)
	mb_, _ := irrModel(b)
	t.Logf("nil union vs zero wrapper: bytes equal %v (%x vs %x), models equal %v", bytes.Equal(ba, bb), ba, bb, ma == mb_)
}

// The depth premise (irrDepthOk) is exact at the boundary.
func chain(k int, innermost *pb.TxnRequest) *pb.InternalRaftRequest {
	t := innermost
	for i := 1; i < k; i++ {
		t = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: t}}}}
	}
	return &pb.InternalRaftRequest{Txn: t}
}

func TestDepthBoundary(t *testing.T) {
	cases := []struct {
		name string
		r    *pb.InternalRaftRequest
	}{
		{"5000 empty txns (depth 10000)", chain(5000, &pb.TxnRequest{})},
		{"5000 txns, innermost a compare (10001)", chain(5000, &pb.TxnRequest{Compare: []*pb.Compare{{}}})},
		{"4999 txns, innermost a compare (9999)", chain(4999, &pb.TxnRequest{Compare: []*pb.Compare{{}}})},
		{"4999 txns, innermost a get (10000)", chain(4999, &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{}}}}})},
		{"5000 txns, innermost a get (10002)", chain(5000, &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{}}}}})},
	}
	for _, c := range cases {
		bs, err := proto.Marshal(c.r)
		if err != nil {
			t.Fatalf("%s: marshal %v", c.name, err)
		}
		d := &pb.InternalRaftRequest{}
		uerr := proto.Unmarshal(bs, d)
		ok := irrDepthOk(c.r)
		t.Logf("%s: irrDepthOk=%v, Unmarshal err=%v", c.name, ok, uerr)
		if ok != (uerr == nil) {
			t.Fatalf("%s: irrDepthOk %v but Unmarshal err %v", c.name, ok, uerr)
		}
		if uerr == nil {
			m0, _ := irrModel(c.r)
			m1, _ := irrModel(d)
			if m0 != m1 {
				t.Fatalf("%s: model changed", c.name)
			}
		}
	}
}
