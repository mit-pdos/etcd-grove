// Package snaplefttest checks, at the raft etcd pins (v3.7.0), the premise that a member's
// snapshot receive (rafthttp's snapshotHandler -> SaveDBFrom) cannot run before the member's
// first WAL Save: a leader sends MsgSnap to a peer only after a response from it, and etcd's
// raft loop sends a follower's responses only after saving the Ready that holds them
// (server/etcdserver/raft.go: Save at :279, follower Send at :340).
package snaplefttest

import (
	"testing"

	"go.etcd.io/raft/v3"
	"google.golang.org/protobuf/proto"
	pb "go.etcd.io/raft/v3/raftpb"
)

type leader struct {
	t  *testing.T
	rn *raft.RawNode
	st *raft.MemoryStorage
}

// drain runs the Ready loop, applying conf changes, and returns the messages to `to`.
func (l *leader) drain(to uint64) []*pb.Message {
	var out []*pb.Message
	for l.rn.HasReady() {
		rd := l.rn.Ready()
		if !raft.IsEmptyHardState(rd.HardState) {
			if err := l.st.SetHardState(rd.HardState); err != nil {
				l.t.Fatal(err)
			}
		}
		if err := l.st.Append(rd.Entries); err != nil {
			l.t.Fatal(err)
		}
		for _, e := range rd.CommittedEntries {
			if e.GetType() == pb.EntryConfChange {
				var cc pb.ConfChange
				if err := proto.Unmarshal(e.GetData(), &cc); err != nil {
					l.t.Fatal(err)
				}
				l.rn.ApplyConfChange(&cc)
			}
		}
		for _, m := range rd.Messages {
			if m.GetTo() == to {
				out = append(out, m)
			}
		}
		l.rn.Advance(rd)
	}
	return out
}

func (l *leader) compactAll() {
	li, _ := l.st.LastIndex()
	cs := l.rn.Status().Config.Voters
	_ = cs
	if _, err := l.st.CreateSnapshot(li, &pb.ConfState{Voters: []uint64{1}, Learners: []uint64{2}}, []byte("s")); err != nil && err != raft.ErrSnapOutOfDate {
		l.t.Fatal(err)
	}
	if err := l.st.Compact(li); err != nil && err != raft.ErrCompacted {
		l.t.Fatal(err)
	}
}

func countSnaps(ms []*pb.Message) int {
	n := 0
	for _, m := range ms {
		if m.GetType() == pb.MsgSnap {
			n++
		}
	}
	return n
}

func TestNoSnapshotBeforeResponse(t *testing.T) {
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
	for i := 0; i < 50; i++ {
		_ = rn.Propose([]byte("x"))
	}
	l.drain(2)
	// add member 2 (a joining member, as a learner so that the leader keeps committing alone)
	cc := &pb.ConfChange{Type: pb.ConfChangeAddLearnerNode.Enum(), NodeId: new(uint64(2))}
	if err := rn.ProposeConfChange(cc); err != nil {
		t.Fatal(err)
	}
	var to2 []*pb.Message
	to2 = append(to2, l.drain(2)...)
	// member 2 never answers (it has not finished its first Save); the leader keeps writing and
	// compacting its whole log, and heartbeats
	for round := 0; round < 200; round++ {
		for i := 0; i < 5; i++ {
			_ = rn.Propose([]byte("y"))
		}
		to2 = append(to2, l.drain(2)...)
		l.compactAll()
		rn.Tick()
		to2 = append(to2, l.drain(2)...)
	}
	if n := countSnaps(to2); n != 0 {
		t.Fatalf("leader sent %d MsgSnap to a member that never answered", n)
	}
	t.Logf("%d messages to the silent member, none a MsgSnap", len(to2))
	// control: once member 2 answers (its MsgAppResp rejection, sent after its first Save), the
	// compacted log makes the leader send a snapshot
	term := rn.Status().Term
	var probe *pb.Message
	for _, m := range to2 {
		if m.GetType() == pb.MsgApp {
			probe = m
		}
	}
	if probe == nil {
		t.Fatal("no MsgApp to member 2")
	}
	if err := rn.Step(&pb.Message{Type: pb.MsgHeartbeatResp.Enum(), From: new(uint64(2)), To: new(uint64(1)), Term: term}); err != nil {
		t.Fatal(err)
	}
	if err := rn.Step(&pb.Message{Type: pb.MsgAppResp.Enum(), From: new(uint64(2)), To: new(uint64(1)), Term: term,
		Index: new(probe.GetIndex()), Reject: new(true), RejectHint: new(uint64(0)), LogTerm: new(uint64(0))}); err != nil {
		t.Fatal(err)
	}
	after := l.drain(2)
	if countSnaps(after) == 0 {
		t.Fatalf("control: no MsgSnap after member 2's rejection (%d messages)", len(after))
	}
}
