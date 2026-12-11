package snaplefttest

// TestSnapshotNeedsResponseFromID checks how far the premise of TestNoSnapshotBeforeResponse
// reaches (#92, P21's condition): the leader's progress is per member ID, not per incarnation.
// Once member 2 has answered, a later compaction makes the leader send it a MsgSnap with no
// further message from it. So a MsgSnap can reach a member before that member's first WAL Save
// only if an earlier incarnation of the same ID answered. Under etcd's crash model that earlier
// incarnation's answer followed its first synced WAL Save (server/etcdserver/raft.go: Save at :276,
// follower Send at :341; storage/wal/wal.go:1513 syncs a Save that changes the hard state), so its
// WAL survives the crash and the next start is a restart, not a first start. Only losing the data
// directory, and starting again under the same ID, reaches a first start with a received
// <index>.snap.db.

import (
	"testing"

	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

func TestSnapshotNeedsResponseFromID(t *testing.T) {
	st := raft.NewMemoryStorage()
	if err := st.ApplySnapshot(&pb.Snapshot{Metadata: &pb.SnapshotMetadata{
		Index: new(uint64(1)), Term: new(uint64(1)), ConfState: &pb.ConfState{Voters: []uint64{1}}}}); err != nil {
		t.Fatal(err)
	}
	rn, err := raft.NewRawNode(&raft.Config{ID: 1, ElectionTick: 10, HeartbeatTick: 1, Storage: st,
		MaxSizePerMsg: 1 << 20, MaxInflightMsgs: 256})
	if err != nil {
		t.Fatal(err)
	}
	l := &leader{t: t, rn: rn, st: st}
	if err := rn.Campaign(); err != nil {
		t.Fatal(err)
	}
	l.drain(2)
	cc := &pb.ConfChange{Type: pb.ConfChangeAddLearnerNode.Enum(), NodeId: new(uint64(2))}
	if err := rn.ProposeConfChange(cc); err != nil {
		t.Fatal(err)
	}
	to2 := l.drain(2)
	term := rn.Status().Term
	// member 2's first incarnation answers once: it accepts the leader's log (it is in
	// StateReplicate afterwards)
	li, _ := st.LastIndex()
	if err := rn.Step(&pb.Message{Type: pb.MsgAppResp.Enum(), From: new(uint64(2)), To: new(uint64(1)), Term: term,
		Index: new(li)}); err != nil {
		t.Fatal(err)
	}
	to2 = append(to2, l.drain(2)...)
	if n := countSnaps(to2); n != 0 {
		t.Fatalf("MsgSnap before the log was compacted (%d)", n)
	}
	if s := rn.Status().Progress[2].State; s.String() != "StateReplicate" {
		t.Fatalf("member 2 in %s, want StateReplicate", s)
	}
	// member 2 is never heard from again (its data directory lost, a new incarnation not yet saved):
	// the leader writes and compacts its whole log, its stream to member 2 then fails
	// (rafthttp reports it unreachable: raft.go:1644-1649, BecomeProbe at Match+1, unpaused,
	// tracker/progress.go:121-122), and its next append finds Match compacted (raft.go:625-629)
	var later []*pb.Message
	for round := 0; round < 5; round++ {
		for i := 0; i < 5; i++ {
			_ = rn.Propose([]byte("y"))
		}
		later = append(later, l.drain(2)...)
		l.compactAll()
		rn.Tick()
		later = append(later, l.drain(2)...)
	}
	if n := countSnaps(later); n != 0 {
		t.Fatalf("MsgSnap while member 2 was in StateReplicate (%d)", n)
	}
	rn.ReportUnreachable(2)
	_ = rn.Propose([]byte("z"))
	later = append(later, l.drain(2)...)
	n := countSnaps(later)
	if n == 0 {
		t.Fatalf("no MsgSnap to member 2 after its first incarnation answered (%d messages)", len(later))
	}
	t.Logf("%d MsgSnap to member 2 with no message from it since its first incarnation's answer", n)
}
