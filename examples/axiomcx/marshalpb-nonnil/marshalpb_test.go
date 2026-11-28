// Package marshalpbnonnil checks proto.MarshalPb.spec's post `l ≠ null → d ≠ slice.nil`
// (Spec/google_golang_org/protobuf/proto/MarshalPb.lean) against protobuf-go v1.36.12's
// proto.Marshal on etcd's and raft's messages at the pins of examples/go.mod.
package marshalpbnonnil

import (
	"testing"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

func check(t *testing.T, name string, m proto.Message, wantNil bool) {
	b, err := proto.Marshal(m)
	if err != nil {
		t.Fatalf("%s: err %v", name, err)
	}
	t.Logf("%s: len=%d cap=%d nil=%v", name, len(b), cap(b), b == nil)
	if (b == nil) != wantNil {
		t.Errorf("%s: b == nil is %v, want %v", name, b == nil, wantNil)
	}
}

func TestMarshalNonNil(t *testing.T) {
	// empty non-nil messages: the claim l ≠ null → d ≠ nil
	check(t, "empty *etcdserverpb.Metadata", &etcdserverpb.Metadata{}, false)
	check(t, "empty *raftpb.HardState", &raftpb.HardState{}, false)
	check(t, "empty *raftpb.Entry", &raftpb.Entry{}, false)
	check(t, "empty *raftpb.ConfState", &raftpb.ConfState{}, false)
	check(t, "empty *walpb.Snapshot", &walpb.Snapshot{}, false)
	check(t, "empty *walpb.Record", &walpb.Record{}, false)
	check(t, "empty *etcdserverpb.InternalRaftRequest", &etcdserverpb.InternalRaftRequest{}, false)
	// non-empty
	id, cid := uint64(1), uint64(2)
	check(t, "non-empty *etcdserverpb.Metadata", &etcdserverpb.Metadata{NodeID: &id, ClusterID: &cid}, false)
	term := uint64(3)
	check(t, "non-empty *raftpb.HardState", &raftpb.HardState{Term: &term}, false)
	// nil *T (l = null): the spec claims nothing; Go gives nil
	check(t, "nil *etcdserverpb.Metadata", (*etcdserverpb.Metadata)(nil), true)
	check(t, "nil *raftpb.HardState", (*raftpb.HardState)(nil), true)
	// two empty encodings alias one zero-size array (emptyBuf): cap 0, no byte owned
	b1, _ := proto.Marshal(&raftpb.HardState{})
	b2, _ := proto.Marshal(&raftpb.Entry{})
	if cap(b1) != 0 || cap(b2) != 0 {
		t.Errorf("empty encodings have cap %d, %d", cap(b1), cap(b2))
	}
}
