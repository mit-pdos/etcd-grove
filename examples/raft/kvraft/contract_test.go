package kvraft

import (
	"hash/fnv"
	"math/rand"
	"strconv"
	"testing"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

func hsOf(term, vote, commit uint64) *pb.HardState {
	return &pb.HardState{Term: new(term), Vote: new(vote), Commit: new(commit)}
}

// TestSplitAllowed checks the split's condition: a Ready that changes the term or the vote from the
// durable hard state is never split; one with a snapshot may be.
func TestSplitAllowed(t *testing.T) {
	d := hsOf(3, 2, 5)
	for _, c := range []struct {
		hs   *pb.HardState
		dhs  *pb.HardState
		want bool
	}{
		{hsOf(3, 2, 7), d, true},  // commit only (with or without a snapshot)
		{hsOf(3, 2, 5), d, true},  // nothing changed (entries only)
		{hsOf(4, 2, 5), d, false}, // the term
		{hsOf(4, 0, 5), d, false}, // the term, the vote cleared
		{hsOf(3, 1, 5), d, false}, // the vote
		{hsOf(1, 0, 0), nil, false},
		{nil, nil, true},
		{hsOf(0, 0, 1), nil, true},
	} {
		if got := splitAllowed(c.hs, c.dhs); got != c.want {
			t.Fatalf("splitAllowed(%v, %v) = %v", c.hs, c.dhs, got)
		}
	}
}

// member is a replica driven by hand: a RawNode on a storage, persisted as Replica.run does by the
// driver's own functions (splitAllowed, saveReady) to its file in dir, and restarted from it as
// start does (openStorage, a random Config.Applied from the log's start to the snapshot's index, or
// 0). Its state machine is a hash chain of the entries it applied (h, at index ai), its snapshots'
// data; snapshots and compactions are taken at the applied index as the snapshotter does (snap).
type member struct {
	t    *testing.T
	id   uint64
	boot *pb.ConfState
	r    *Replica
	hs   *pb.HardState
	rn   *raft.RawNode
	h    uint64
	ai   uint64
	// rafted: raft's applied index (Replica.run's)
	rafted uint64
	// split: whether the last Ready was written split; writes: how many writes it made
	split  bool
	writes int
	// commitWrite: whether a commit-only Ready is written (nil: one time in two, as Replica.run)
	commitWrite func() bool
	// applied: the state machine's hash at each index applied, shared by the members (nil: unchecked)
	applied map[uint64]uint64
}

func memberConfig(id uint64, s *Storage, applied uint64) *raft.Config {
	return &raft.Config{ID: id, ElectionTick: 10, HeartbeatTick: 1, Storage: s, MaxSizePerMsg: 1 << 20,
		MaxInflightMsgs: 256, PreVote: true, Logger: quietLogger{}, Applied: applied}
}

func newMember(t *testing.T, dir string, id uint64, boot *pb.ConfState) *member {
	m := &member{t: t, id: id, boot: boot}
	m.r = &Replica{file: FileOf(dir, id), stats: &Stats{}}
	m.recover()
	return m
}

// encodeApp is the state machine (h, ai) as a snapshot's data; decodeApp reads it back.
func encodeApp(h, ai uint64) []byte { return putUint64(putUint64(nil, h), ai) }

func decodeApp(b []byte) (uint64, uint64) {
	h, r, _ := getUint64(b)
	ai, _, _ := getUint64(r)
	return h, ai
}

// recover restarts the member from its file, as start does.
func (m *member) recover() {
	st := newStorage(m.boot)
	if data, ok := durable.Read(m.r.file); ok {
		s, good := openStorage(m.boot, []byte(data))
		if !good {
			panic("kvraft: a file this package did not write")
		}
		st = s
	}
	m.r.storage = st
	m.hs = st.img.hs
	snap, _ := st.MemoryStorage.Snapshot()
	index := snap.GetMetadata().GetIndex()
	m.h, m.ai = 0, 0
	if index != 0 {
		m.h, m.ai = decodeApp(snap.GetData())
	}
	first, _ := st.FirstIndex()
	applied := uint64(0)
	if !oneIn(3) {
		applied = first - 1 + below(index-(first-1)+1)
	}
	m.rafted = first - 1
	if applied != 0 {
		m.rafted = applied
	}
	rn, err := raft.NewRawNode(memberConfig(m.id, st, applied))
	if err != nil {
		m.t.Fatal(err)
	}
	m.rn = rn
}

// apply applies committed entries to the state machine, skipping those its snapshot covers.
func (m *member) apply(ents []*pb.Entry) {
	for _, e := range ents {
		m.rafted = e.GetIndex()
		if e.GetIndex() <= m.ai {
			continue
		}
		if e.GetIndex() != m.ai+1 {
			m.t.Fatalf("replica %d: entry %d applied after %d", m.id, e.GetIndex(), m.ai)
		}
		x := fnv.New64a()
		x.Write(putUint64(putUint64(nil, m.h), e.GetIndex()))
		x.Write(e.GetData())
		m.h, m.ai = x.Sum64(), e.GetIndex()
		if m.applied != nil {
			if h, ok := m.applied[m.ai]; ok && h != m.h {
				m.t.Fatalf("replica %d: state at index %d differs from another replica's", m.id, m.ai)
			}
			m.applied[m.ai] = m.h
		}
	}
}

// snap is the snapshotter's step (Replica.snapshot): a snapshot at the applied index, a compaction
// to a random index from the log's start to the least of the snapshot's and raft's applied index,
// the image written one time in two.
func (m *member) snap() {
	s := m.r.storage
	changed := false
	m.r.dmu.Lock()
	if m.ai > s.snapIndex() {
		if err := s.CreateSnapshot(m.ai, m.boot, encodeApp(m.h, m.ai)); err == nil {
			changed = true
		}
	}
	first, _ := s.FirstIndex()
	hi := s.snapIndex()
	if m.rafted < hi {
		hi = m.rafted
	}
	if hi >= first && oneIn(2) {
		if s.Compact(first+below(hi-first+1)) == nil {
			changed = true
		}
	}
	m.r.dmu.Unlock()
	if changed && oneIn(2) {
		m.r.persist()
	}
}

// ready handles one Ready as Replica.run does (split when splitAllowed, the atomic image otherwise;
// forceSplit splits regardless, to show what splitAllowed prevents), crashing after crash(rd, imgs)
// of its writes imgs (crash nil, or a result outside 0..len(imgs): no crash) and then restarting
// from the file. It returns the Ready's messages if they were sent (no crash) and its committed
// entries (applied).
func (m *member) ready(forceSplit bool, crash func(rd *raft.Ready, imgs [][]byte) int) ([]*pb.Message, []*pb.Entry) {
	rd := m.rn.Ready()
	snap := !raft.IsEmptySnap(rd.Snapshot)
	changed := !raft.IsEmptyHardState(rd.HardState)
	sync := snap || len(rd.Entries) != 0 || (changed && raft.MustSync(rd.HardState, m.hs, 0))
	prev := m.hs
	if changed {
		m.hs = rd.HardState
	}
	write := sync
	if !sync && changed {
		if m.commitWrite != nil {
			write = m.commitWrite()
		} else {
			write = oneIn(2)
		}
	}
	split := splitAllowed(m.hs, prev) || forceSplit
	m.r.dmu.Lock()
	imgs := m.r.storage.saveReady(snap, rd.Snapshot, changed, rd.HardState, rd.Entries, write, split, m.r.stats)
	m.r.dmu.Unlock()
	m.split = write && split
	m.writes = len(imgs)
	k := -1
	if crash != nil {
		k = crash(&rd, imgs)
	}
	for i, b := range imgs {
		if i == k {
			break
		}
		durable.Write(m.r.file, string(b))
	}
	if k >= 0 && k <= len(imgs) {
		m.recover()
		return nil, nil
	}
	if snap {
		m.h, m.ai = decodeApp(rd.Snapshot.GetData())
		m.rafted = m.ai
	}
	m.apply(rd.CommittedEntries)
	m.rn.Advance(rd)
	return rd.Messages, rd.CommittedEntries
}

// after is the crash point "after k writes".
func after(k int) func(*raft.Ready, [][]byte) int {
	return func(*raft.Ready, [][]byte) int { return k }
}

// TestContractTier2TermZero is the tier-2 panic scenario, at the driver: a first Ready that raises
// the term 0 -> 1 with entry 1@1, crashed between the two writes it would make if it were split,
// then a pre-vote the restarted replica rejects. The driver writes that Ready as the atomic image
// (the term changed), so the crash leaves the Ready either wholly durable or not at all, and the
// rejection does not panic ("term should be set when sending MsgPreVoteResp"). With the split
// forced (what tier 1 excludes), the outcome is logged.
func TestContractTier2TermZero(t *testing.T) {
	for _, force := range []bool{false, true} {
		t.Run("forceSplit="+strconv.FormatBool(force), func(t *testing.T) {
			boot := &pb.ConfState{Voters: []uint64{1, 2, 3}}
			dir := t.TempDir()
			ms := map[uint64]*member{}
			for id := uint64(1); id <= 3; id++ {
				ms[id] = newMember(t, dir, id, boot)
			}
			var net []*pb.Message
			ready := func(id uint64) {
				msgs, _ := ms[id].ready(false, nil)
				net = append(net, msgs...)
			}
			deliver := func(keep func(*pb.Message) bool) {
				msgs := net
				net = nil
				for _, m := range msgs {
					if keep(m) {
						ms[m.GetTo()].rn.Step(m)
					}
				}
			}
			all := func(*pb.Message) bool { return true }
			to := func(id uint64) func(*pb.Message) bool {
				return func(m *pb.Message) bool { return m.GetTo() == id }
			}
			// 1. replica 1 wins term 1 with replica 2's votes; replica 3 hears nothing
			ms[1].rn.Campaign()
			ready(1)
			deliver(to(2))
			ready(2)
			deliver(all)
			ready(1)
			deliver(to(2))
			ready(2)
			deliver(all)
			ready(1)
			if ms[1].rn.Status().RaftState != raft.StateLeader {
				t.Fatalf("replica 1 is %v", ms[1].rn.Status().RaftState)
			}
			// 2. only replica 3 gets the MsgApp: its Ready raises the term 0 -> 1 and carries 1@1;
			// it crashes after the first write
			deliver(to(3))
			if !ms[3].rn.HasReady() {
				t.Fatal("replica 3 has no Ready")
			}
			ms[3].ready(force, after(1))
			if !force && ms[3].split {
				t.Fatal("a term change split")
			}
			if force && ms[3].writes != 2 {
				t.Fatalf("the forced split made %d writes, want 2", ms[3].writes)
			}
			st := ms[3].rn.Status().HardState
			last, _ := ms[3].r.storage.LastIndex()
			t.Logf("replica 3 restarted at term %d, last index %d (split %v)", st.GetTerm(), last, ms[3].split)
			if !force && (st.GetTerm() != 1 || last != 1) {
				t.Fatalf("replica 3: term %d, last index %d after the atomic image", st.GetTerm(), last)
			}
			net = nil
			// 3. replica 2 (term 1, empty log) pre-campaigns; replica 3 rejects (its log is ahead)
			ms[2].rn.Campaign()
			ready(2)
			var panicked any
			func() {
				defer func() { panicked = recover() }()
				deliver(to(3))
				for ms[3].rn.HasReady() {
					ready(3)
				}
			}()
			if panicked != nil && !force {
				t.Fatalf("replica 3 panicked: %v", panicked)
			}
			t.Logf("panic: %v", panicked)
		})
	}
}

// TestContractCrashes runs three replicas persisted as Replica.run does, driven by hand with random
// message loss and reordering, proposals, elections, snapshots and compactions (sent to lagging
// replicas as MsgSnap), and crashes at every point of a Ready's writes (before them, between any two,
// after them), each followed by a restart from the file; it checks that no replica panics, that
// every replica applies the entries without a gap, and that the replicas' states agree at every index.
func TestContractCrashes(t *testing.T) {
	steps := 20000
	if testing.Short() {
		steps = 4000
	}
	var total [NumStats]uint64
	totalApplied, totalSplits, totalBetween, totalSnapCrash := 0, 0, 0, 0
	for seed := int64(1); seed <= 16; seed++ {
		rnd := rand.New(rand.NewSource(seed))
		boot := &pb.ConfState{Voters: []uint64{1, 2, 3}}
		dir := t.TempDir()
		applied := map[uint64]uint64{}
		ms := map[uint64]*member{}
		for id := uint64(1); id <= 3; id++ {
			ms[id] = newMember(t, dir, id, boot)
			ms[id].applied = applied
		}
		var net []*pb.Message
		splits, crashes, between, snapCrash := 0, 0, 0, 0
		for i := 0; i < steps; i++ {
			m := ms[uint64(1+rnd.Intn(3))]
			switch k := rnd.Intn(12); {
			case k < 3:
				m.rn.Tick()
			case k < 4:
				m.rn.Propose([]byte("p" + strconv.Itoa(i)))
			case k < 5:
				m.snap()
			case k < 8:
				if len(net) != 0 {
					j := rnd.Intn(len(net))
					msg := net[j]
					net = append(net[:j], net[j+1:]...)
					// a replica cut off for a while (1 in 3 of a step's messages to 3 are lost)
					lost := rnd.Intn(8) == 0 || (msg.GetTo() == 3 && (i/400)%2 == 1 && rnd.Intn(3) != 0)
					if !lost {
						ms[msg.GetTo()].rn.Step(msg)
					} else if msg.GetType() == pb.MessageType_MsgSnap {
						ms[msg.GetFrom()].rn.ReportSnapshot(msg.GetTo(), raft.SnapshotFailure)
					}
				}
			default:
				if !m.rn.HasReady() {
					continue
				}
				crashed := false
				k := -1
				before := m.r.stats.Snapshot()
				// a crash one time in 12, or in 3 in a split Ready of several writes
				crash := func(_ *raft.Ready, imgs [][]byte) int {
					if rnd.Intn(12) == 0 || (len(imgs) > 1 && rnd.Intn(4) == 0) {
						k = rnd.Intn(len(imgs) + 1)
						crashed = true
					}
					return k
				}
				msgs, _ := m.ready(false, crash)
				now := m.r.stats.Snapshot()
				if crashed {
					crashes++
				}
				if m.split && m.writes > 1 {
					splits++
					if crashed && k > 0 && k < m.writes {
						between++
						if k == 1 && now[StSnapshotsWrittenApart] > before[StSnapshotsWrittenApart] {
							snapCrash++
						}
					}
				}
				net = append(net, msgs...)
			}
		}
		t.Logf("seed %d: %d indices applied, %d split Readys, %d crashes (%d inside a split, %d after a snapshot written alone)",
			seed, len(applied), splits, crashes, between, snapCrash)
		for _, mm := range ms {
			v := mm.r.stats.Snapshot()
			for j := range v {
				total[j] += v[j]
			}
		}
		totalApplied += len(applied)
		totalSplits += splits
		totalBetween += between
		totalSnapCrash += snapCrash
	}
	t.Logf("%s", FormatStats(total))
	if totalApplied == 0 || totalSplits == 0 || totalBetween == 0 || totalSnapCrash == 0 ||
		total[StEntryChunksWritten] == 0 || total[StSnapshotsWrittenApart] == 0 || total[StEntriesWrittenApart] == 0 {
		t.Fatalf("applied %d, splits %d, crashes inside a split %d, after a snapshot alone %d; %s",
			totalApplied, totalSplits, totalBetween, totalSnapCrash, FormatStats(total))
	}
}

// TestContractSplitAfterCompaction: a commit-only Ready left unwritten (the durable commit stays
// below the in-memory one), then a snapshot and a compaction at the applied index, above the durable
// commit, whose own write is skipped (as the snapshotter does one time in two), then a split Ready
// with entries, crashed after its writes. Its writes hold the hard state before it, whose commit is
// the in-memory one (at least the log's start and the snapshot's index, which are at most the
// applied index), so the restart starts there.
func TestContractSplitAfterCompaction(t *testing.T) {
	boot := &pb.ConfState{Voters: []uint64{1}}
	m := newMember(t, t.TempDir(), 1, boot)
	never := func() bool { return false }
	m.commitWrite = never
	m.rn.Campaign()
	for m.rn.HasReady() {
		m.ready(false, nil)
	}
	m.rn.Propose([]byte("a"))
	for m.rn.HasReady() {
		m.ready(false, nil)
	}
	applied := m.hs.GetCommit()
	data, _ := durable.Read(m.r.file)
	durableCommit, _, _ := getUint64([]byte(data)[16:])
	if applied < 2 || durableCommit >= applied {
		t.Fatalf("in-memory commit %d, durable commit %d: want the durable one below", applied, durableCommit)
	}
	// the snapshotter: a snapshot and a compaction at the applied index, not written
	m.r.dmu.Lock()
	if err := m.r.storage.CreateSnapshot(applied, boot, encodeApp(m.h, m.ai)); err != nil {
		t.Fatal(err)
	}
	if err := m.r.storage.Compact(applied); err != nil {
		t.Fatal(err)
	}
	m.r.dmu.Unlock()
	// a split Ready with an entry, crashed after the image
	m.rn.Propose([]byte("b"))
	var panicked any
	func() {
		defer func() { panicked = recover() }()
		m.ready(false, after(1))
	}()
	if panicked != nil {
		t.Fatalf("restart after the split's first write: %v", panicked)
	}
	if !m.split {
		t.Fatal("the Ready was not split")
	}
	first, _ := m.r.storage.FirstIndex()
	if first != applied+1 || m.hs.GetCommit() < applied {
		t.Fatalf("restarted at first index %d, commit %d; want %d, at least %d", first, m.hs.GetCommit(), applied+1, applied)
	}
}
