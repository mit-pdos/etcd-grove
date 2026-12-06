package wal_test

import (
	"testing"

	"go.etcd.io/raft/v3"
)

// deliver delivers queued messages over the allowed links until the queue is empty, dropping
// those on cut links.
func (s *sim) flush(allowed func(from, to uint64) bool) {
	for steps := 0; len(s.queue) > 0; steps++ {
		if steps > 200 {
			s.logf("flush: still %d messages after 200 deliveries (livelock), dropping", len(s.queue))
			s.queue = nil
			return
		}
		m := s.queue[0]
		s.queue = s.queue[1:]
		if allowed(m.GetFrom(), m.GetTo()) {
			_ = s.node(m.GetTo()).rn.Step(m)
		}
		for _, n := range s.nodes {
			s.handle(n)
		}
	}
}

func links(pairs ...[2]uint64) func(from, to uint64) bool {
	return func(from, to uint64) bool {
		for _, p := range pairs {
			if (p[0] == from && p[1] == to) || (p[0] == to && p[1] == from) {
				return true
			}
		}
		return false
	}
}

func all(from, to uint64) bool { return true }

// ownSnapshot takes an etcd disk snapshot at n's applied index, as EtcdServer.snapshot
// (server/etcdserver/server.go): CreateSnapshot, SaveSnap (the WAL snapshot record), compact.
func (s *sim) ownSnapshot(n *node) {
	sn, err := n.st.CreateSnapshot(n.applied, n.snap.GetMetadata().GetConfState(), nil)
	if err != nil {
		s.t.Fatal(err)
	}
	if err := n.w.SaveSnapshot(walSnapOf(sn)); err != nil {
		s.t.Fatal(err)
	}
	n.snap = sn
	n.snapRecv = false
	n.st.Compact(n.applied)
}

func (s *sim) campaign(n *node) {
	if err := n.rn.Campaign(); err != nil {
		s.t.Fatal(err)
	}
	s.handle(n)
}

func (s *sim) propose(n *node, d string) {
	if err := n.rn.Propose([]byte(d)); err != nil {
		s.t.Fatal(err)
	}
	s.handle(n)
}

func logStr(n *node) []uint64 { _, t := logOf(n.st); return t }

// TestOwnSnapshotResurrectsTruncatedTail: an old leader's uncommitted tail, overwritten by a
// new leader below the index of the node's next own snapshot, comes back on restart (ReadAll
// ignores the overwriting entries, which sit at or below the start snapshot), lowering the
// node's last term; its vote then elects a leader missing a committed entry, which commits a
// different entry at that index.
func TestOwnSnapshotResurrectsTruncatedTail(t *testing.T) {
	smallSegments(t)
	for _, pv := range []bool{false, true} {
		t.Run(map[bool]string{false: "plain", true: "prevote+checkquorum"}[pv], func(t *testing.T) {
			ownSnapshotScenario(t, pv)
		})
	}
}

func ownSnapshotScenario(t *testing.T, pv bool) {
	s := newSim(t, 1, simCfg{n: 3, snapEvery: 1 << 62, preVote: pv, checkQuo: pv})
	s.soft = true
	n1, n2, n3 := s.node(1), s.node(2), s.node(3)

	// Term 2: n1 leads; its empty entry 2 commits everywhere.
	s.campaign(n1)
	s.flush(all)
	s.propose(n1, "x") // 3/2, replicated to all and committed
	s.flush(all)
	t.Logf("after term 2: n1 %v n2 %v n3 %v", logStr(n1), logStr(n2), logStr(n3))

	// n1 is cut off and keeps accepting proposals: entries 4..8 of term 2, in its WAL only.
	for _, d := range []string{"u1", "u2", "u3", "u4", "u5"} {
		s.propose(n1, d)
	}
	s.flush(func(from, to uint64) bool { return false })
	// n2 and n3 stop hearing from n1 (their leader leases expire; with CheckQuorum n1 steps
	// down, keeping its tail).
	for i := 0; i < 25; i++ {
		for _, n := range s.nodes {
			n.rn.Tick()
			s.handle(n)
		}
		s.flush(func(from, to uint64) bool { return false })
	}

	// Term 3: n2 leads with n3's vote; its empty entry 4/3 reaches n3; then the n2-n3 link
	// fails and n1 comes back (n1-n2 only).
	s.campaign(n2)
	s.flush(links([2]uint64{2, 3}))
	t.Logf("after term 3 election: n1 %v n2 %v n3 %v", logStr(n1), logStr(n2), logStr(n3))
	s.propose(n2, "a") // 5/3, client write "a": replicated to n1 only, committed by {n1, n2}
	for i := 0; i < 20; i++ {
		n2.rn.Tick() // heartbeats make n1 (higher term) step down and accept n2's appends
		s.handle(n2)
		s.flush(links([2]uint64{1, 2}))
	}
	t.Logf("after n1 rejoins n2: n1 %v (applied %d) n2 %v (applied %d) n3 %v", logStr(n1), n1.applied, logStr(n2), n2.applied, logStr(n3))
	if c, ok := s.committed[5]; !ok || c.data != "a" {
		t.Fatalf("setup: 5/3 \"a\" not committed: %v", s.committed)
	}

	// n1 takes its periodic disk snapshot at its applied index 5, then restarts.
	s.ownSnapshot(n1)
	t.Logf("n1 snapshot at %d, memory log %v", n1.applied, logStr(n1))
	s.crash(n1)
	t.Logf("n1 after restart: first %d log %v", n1.snap.GetMetadata().GetIndex(), logStr(n1))

	// n3 (log ends 4/3, lacking committed 5/3) campaigns; n2 is unreachable.
	s.campaign(n3)
	s.flush(links([2]uint64{1, 3}))
	st := n3.rn.Status()
	t.Logf("n3 state %v term %d log %v", st.RaftState, st.GetTerm(), logStr(n3))
	if st.RaftState != raft.StateLeader {
		t.Logf("n3 did not win: no violation")
		return
	}
	s.propose(n3, "b")
	for i := 0; i < 5; i++ {
		n3.rn.Tick()
		s.handle(n3)
		s.flush(links([2]uint64{1, 3}))
	}
	t.Logf("n3 after its term: log %v applied %d", logStr(n3), n3.applied)
	// n2 comes back: n3's appends conflict with n2's committed entry 5.
	func() {
		defer func() {
			if r := recover(); r != nil {
				t.Logf("n2 panicked: %v", r)
			}
		}()
		for i := 0; i < 3; i++ {
			n3.rn.Tick()
			s.handle(n3)
			s.flush(all)
		}
	}()
	t.Logf("end: n1 %v applied %d, n2 %v applied %d, n3 %v applied %d", logStr(n1), n1.applied, logStr(n2), n2.applied, logStr(n3), n3.applied)
	for _, v := range s.violations {
		t.Logf("violation: %s", v)
	}
	if len(s.violations) > 0 {
		t.Errorf("%d safety violations", len(s.violations))
	}
}
