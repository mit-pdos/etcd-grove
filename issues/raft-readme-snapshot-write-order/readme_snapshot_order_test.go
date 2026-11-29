package raft

// A follower receives a snapshot (MsgSnap) from the leader. The application persists the Ready as
// the raft README's "Usage" step 1 says, in order: Entries first, then HardState and Snapshot,
// and the machine crashes between the HardState write and the Snapshot write. The node restarts
// from what is durable (a MemoryStorage rebuilt from it): NewRawNode panics in loadState.
import (
	"fmt"
	"testing"

	pb "go.etcd.io/raft/v3/raftpb"
)

type sdisk struct {
	snap *pb.Snapshot
	ents []*pb.Entry
	hs   *pb.HardState
}

func (d *sdisk) appendEnts(es []*pb.Entry) (gap bool) {
	if len(es) == 0 {
		return false
	}
	first := uint64(1)
	if d.snap != nil {
		first = d.snap.GetMetadata().GetIndex() + 1
	}
	i := es[0].GetIndex()
	if i > first+uint64(len(d.ents)) {
		return true
	}
	if i < first {
		es = es[first-i:]
		i = first
	}
	d.ents = append(append([]*pb.Entry(nil), d.ents[:i-first]...), es...)
	return false
}

func (d *sdisk) storage() *MemoryStorage {
	s := newTestMemoryStorage(withPeers(1, 2, 3))
	if d.snap != nil {
		if err := s.ApplySnapshot(d.snap); err != nil {
			panic(err)
		}
	}
	if err := s.Append(d.ents); err != nil {
		panic(err)
	}
	if d.hs != nil {
		if err := s.SetHardState(d.hs); err != nil {
			panic(err)
		}
	}
	return s
}

func runSnapOrder(t *testing.T, order string) string {
	type member struct {
		rn *RawNode
		s  *MemoryStorage
	}
	ms := map[uint64]*member{}
	for id := uint64(1); id <= 3; id++ {
		s := newTestMemoryStorage(withPeers(1, 2, 3))
		rn, err := NewRawNode(newTestConfig(id, 10, 1, s))
		if err != nil {
			t.Fatal(err)
		}
		ms[id] = &member{rn: rn, s: s}
	}
	d := &sdisk{hs: &pb.HardState{}}
	cut := map[uint64]bool{}
	crash := false
	dead := false
	outcome := ""
	stabilize := func() {
		for busy := true; busy; {
			busy = false
			var msgs []*pb.Message
			for id := uint64(1); id <= 3; id++ {
				m := ms[id]
				if id == 3 && dead {
					continue
				}
				if !m.rn.HasReady() {
					continue
				}
				busy = true
				rd := m.rn.Ready()
				snap := !IsEmptySnap(rd.Snapshot)
				if id == 3 {
					if crash && snap {
						crash = false
						switch order {
						case "etcd":
							d.snap, d.ents = rd.Snapshot, nil
						case "readme":
							if d.appendEnts(rd.Entries) {
								outcome += "entries past a gap; "
							}
							if !IsEmptyHardState(rd.HardState) {
								d.hs = rd.HardState
							}
						}
						outcome += fmt.Sprintf("crash: durable snap %d, hs commit %d, log last %d; ",
							d.snap.GetMetadata().GetIndex(), d.hs.GetCommit(),
							d.snap.GetMetadata().GetIndex()+uint64(len(d.ents)))
						func() {
							defer func() {
								if p := recover(); p != nil {
									outcome += fmt.Sprintf("restart PANICS: %v", p)
									dead, cut[3] = true, true
								}
							}()
							s := d.storage()
							rn, err := NewRawNode(newTestConfig(3, 10, 1, s))
							if err != nil {
								t.Fatal(err)
							}
							m.rn, m.s = rn, s
							outcome += fmt.Sprintf("restart ok: commit %d term %d; ",
								rn.raft.raftLog.committed, rn.raft.Term)
						}()
						continue
					}
					if snap {
						d.snap, d.ents = rd.Snapshot, nil
					}
					d.appendEnts(rd.Entries)
					if !IsEmptyHardState(rd.HardState) {
						d.hs = rd.HardState
					}
				}
				if snap {
					_ = m.s.ApplySnapshot(rd.Snapshot)
				}
				if !IsEmptyHardState(rd.HardState) {
					_ = m.s.SetHardState(rd.HardState)
				}
				_ = m.s.Append(rd.Entries)
				msgs = append(msgs, rd.Messages...)
				m.rn.Advance(rd)
			}
			for _, msg := range msgs {
				if !cut[msg.GetFrom()] && !cut[msg.GetTo()] {
					_ = ms[msg.GetTo()].rn.Step(msg)
				}
			}
		}
	}
	if err := ms[1].rn.Campaign(); err != nil {
		t.Fatal(err)
	}
	stabilize()
	cut[3] = true
	for i := 0; i < 5; i++ {
		_ = ms[1].rn.Propose([]byte(fmt.Sprintf("a%d", i)))
		stabilize()
	}
	// the leader snapshots and compacts at its applied index
	ld := ms[1]
	ai := ld.rn.raft.raftLog.applied
	if _, err := ld.s.CreateSnapshot(ai, &pb.ConfState{Voters: []uint64{1, 2, 3}}, []byte("state")); err != nil {
		t.Fatal(err)
	}
	if err := ld.s.Compact(ai); err != nil {
		t.Fatal(err)
	}
	cut[3] = false
	crash = true
	for i := 0; i < 3; i++ {
		ld.rn.Tick()
		stabilize()
	}
	if crash {
		t.Fatal("node 3 got no snapshot")
	}
	if !contains(outcome, "PANICS") {
		ld.rn.ReportSnapshot(3, SnapshotFailure) // the crashed node never acknowledged it
		_ = ld.rn.Propose([]byte("b"))
		for i := 0; i < 20; i++ {
			ld.rn.Tick()
			stabilize()
		}
		c := ld.rn.raft.raftLog.committed
		t1, _ := ld.rn.raft.raftLog.term(c)
		t3, _ := ms[3].rn.raft.raftLog.term(c)
		outcome += fmt.Sprintf("then: leader commit %d, node 3 commit %d, terms at %d: %d/%d", c,
			ms[3].rn.raft.raftLog.committed, c, t1, t3)
	}
	return outcome
}

func contains(s, sub string) bool {
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return true
		}
	}
	return false
}

func TestReadmeOrderSnapshotRestart(t *testing.T) {
	out := runSnapOrder(t, "readme")
	t.Log(out)
	if contains(out, "PANICS") {
		t.Fatalf("restart after a crash between the HardState and the Snapshot write, in the README's order: %s", out)
	}
}
