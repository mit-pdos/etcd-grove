package kvraft

import (
	"bytes"
	"math/rand"
	"strconv"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

func hsOf(term, vote, commit uint64) *pb.HardState {
	return &pb.HardState{Term: new(term), Vote: new(vote), Commit: new(commit)}
}

// TestSplitAllowed checks tier 1's condition: a Ready that installs a snapshot or changes the term
// or the vote from the durable hard state is never split.
func TestSplitAllowed(t *testing.T) {
	d := hsOf(3, 2, 5)
	for _, c := range []struct {
		snap bool
		hs   *pb.HardState
		dhs  *pb.HardState
		want bool
	}{
		{false, hsOf(3, 2, 7), d, true},  // commit only
		{false, hsOf(3, 2, 5), d, true},  // nothing changed (entries only)
		{false, hsOf(4, 2, 5), d, false}, // the term
		{false, hsOf(4, 0, 5), d, false}, // the term, the vote cleared
		{false, hsOf(3, 1, 5), d, false}, // the vote
		{true, hsOf(3, 2, 9), d, false},  // a snapshot
		{false, hsOf(1, 0, 0), nil, false},
		{false, nil, nil, true},
		{false, hsOf(0, 0, 1), nil, true},
	} {
		if got := splitAllowed(c.snap, c.hs, c.dhs); got != c.want {
			t.Fatalf("splitAllowed(%v, %v, %v) = %v", c.snap, c.hs, c.dhs, got)
		}
	}
}

// TestEntriesHardState checks the split's first hard state: the image's term and vote, the commit
// before the Ready raised to the image's snapshot index and log start, capped at the image's commit.
func TestEntriesHardState(t *testing.T) {
	m := &image{hs: hsOf(3, 2, 9), snap: &pb.Snapshot{Metadata: &pb.SnapshotMetadata{Index: new(uint64(5))}}, prev: 6}
	for _, c := range []struct{ prevCommit, want uint64 }{{0, 6}, {5, 6}, {7, 7}, {12, 9}} {
		hs := entriesHardState(m, c.prevCommit)
		if hs.GetTerm() != 3 || hs.GetVote() != 2 || hs.GetCommit() != c.want {
			t.Fatalf("entriesHardState(%d) = %v, want commit %d", c.prevCommit, hs, c.want)
		}
	}
}

// member is a replica driven by hand: a RawNode on a storage, persisted in contract mode by the
// driver's own functions (splitAllowed, entriesHardState, persistEntries, persist) to its file in
// dir, and restarted from it as start does (openStorage).
type member struct {
	t    *testing.T
	id   uint64
	boot *pb.ConfState
	r    *Replica
	hs   *pb.HardState
	rn   *raft.RawNode
	// split: whether the last Ready was written split
	split bool
	// commitWrite: whether a commit-only Ready is written (nil: one time in two, as runContract)
	commitWrite func() bool
}

func memberConfig(id uint64, s *Storage) *raft.Config {
	return &raft.Config{ID: id, ElectionTick: 10, HeartbeatTick: 1, Storage: s, MaxSizePerMsg: 1 << 20,
		MaxInflightMsgs: 256, PreVote: true, Logger: quietLogger{}}
}

func newMember(t *testing.T, dir string, id uint64, boot *pb.ConfState) *member {
	m := &member{t: t, id: id, boot: boot}
	m.r = &Replica{file: FileOf(dir, id), stats: &Stats{}}
	m.recover()
	return m
}

// recover restarts the member from its file, as startContract does.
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
	rn, err := raft.NewRawNode(memberConfig(m.id, st))
	if err != nil {
		m.t.Fatal(err)
	}
	m.rn = rn
}

// ready handles one Ready as runContract does (split chooses between the split and the image when
// splitAllowed; forceSplit splits regardless, to show what tier 1 prevents), crashing after
// crashAfter writes (0, 1 or 2; -1 never) and then restarting from the files. It returns the
// Ready's messages if they were sent (no crash before the end) and its committed entries.
func (m *member) ready(split func() bool, forceSplit bool, crashAfter int) ([]*pb.Message, []*pb.Entry) {
	rd := m.rn.Ready()
	snap := !raft.IsEmptySnap(rd.Snapshot)
	changed := !raft.IsEmptyHardState(rd.HardState)
	sync := snap || len(rd.Entries) != 0 || (changed && raft.MustSync(rd.HardState, m.hs, 0))
	prev := m.hs
	if snap {
		m.r.storage.ApplySnapshot(rd.Snapshot)
	}
	if changed {
		m.r.storage.SetHardState(rd.HardState)
		m.hs = rd.HardState
	}
	m.r.storage.Append(rd.Entries)
	allowed := splitAllowed(snap, m.hs, prev) || forceSplit
	write := sync
	if !sync && changed {
		if m.commitWrite != nil {
			write = m.commitWrite()
		} else {
			write = oneIn(2)
		}
	}
	var steps []func()
	m.split = false
	if write {
		if !allowed || !split() {
			steps = append(steps, func() { m.r.persist() })
		} else {
			m.split = true
			if len(rd.Entries) != 0 && !forceSplit {
				steps = append(steps, func() { persistEntries(m.r, prev.GetCommit()) })
			} else if len(rd.Entries) != 0 {
				// the torn write tier 1 excludes: the entries with the hard state before the Ready
				steps = append(steps, func() { durable.Write(m.r.file, string(encodeWith(m.r.storage, prev))) })
			}
			steps = append(steps, func() { m.r.persist() })
		}
	}
	for i, f := range steps {
		if i == crashAfter {
			m.recover()
			return nil, nil
		}
		f()
	}
	if crashAfter >= 0 && crashAfter >= len(steps) {
		m.recover()
		return nil, nil
	}
	m.rn.Advance(rd)
	return rd.Messages, rd.CommittedEntries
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
			never := func() bool { return false }
			ready := func(id uint64) {
				msgs, _ := ms[id].ready(never, false, -1)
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
			ms[3].ready(func() bool { return true }, force, 1)
			if !force && ms[3].split {
				t.Fatal("a term change split")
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

// TestContractCrashes runs three replicas in contract mode, driven by hand with random message loss
// and reordering, proposals, elections and crashes at every point of a Ready's writes (before
// them, between the split's two, after them), each followed by a restart from the files; it checks
// that no replica panics and that the replicas never apply different entries at an index.
func TestContractCrashes(t *testing.T) {
	steps := 3000
	if testing.Short() {
		steps = 500
	}
	totalApplied, totalSplits, totalBetween := 0, 0, 0
	for seed := int64(1); seed <= 12; seed++ {
		rnd := rand.New(rand.NewSource(seed))
		boot := &pb.ConfState{Voters: []uint64{1, 2, 3}}
		dir := t.TempDir()
		ms := map[uint64]*member{}
		for id := uint64(1); id <= 3; id++ {
			ms[id] = newMember(t, dir, id, boot)
		}
		applied := map[uint64][]byte{}
		var net []*pb.Message
		splits, crashes, between := 0, 0, 0
		split := func() bool { return rnd.Intn(2) == 0 }
		for i := 0; i < steps; i++ {
			m := ms[uint64(1+rnd.Intn(3))]
			switch k := rnd.Intn(10); {
			case k < 3:
				m.rn.Tick()
			case k < 4:
				m.rn.Propose([]byte("p" + strconv.Itoa(i)))
			case k < 7:
				if len(net) != 0 {
					j := rnd.Intn(len(net))
					msg := net[j]
					net = append(net[:j], net[j+1:]...)
					if rnd.Intn(8) != 0 {
						ms[msg.GetTo()].rn.Step(msg)
					}
				}
			default:
				if !m.rn.HasReady() {
					continue
				}
				crash := -1
				if rnd.Intn(6) == 0 {
					crash = []int{0, 1, 1, 2}[rnd.Intn(4)]
					crashes++
				}
				msgs, ents := m.ready(split, false, crash)
				if m.split {
					splits++
					if crash == 1 {
						between++
					}
				}
				net = append(net, msgs...)
				for _, e := range ents {
					if e.GetType() != pb.EntryNormal || len(e.GetData()) == 0 {
						continue
					}
					if prev, ok := applied[e.GetIndex()]; ok && !bytes.Equal(prev, e.GetData()) {
						t.Fatalf("seed %d: index %d applied as %q and %q", seed, e.GetIndex(), prev, e.GetData())
					}
					applied[e.GetIndex()] = e.GetData()
				}
			}
		}
		t.Logf("seed %d: %d entries applied, %d splits, %d crashes (%d between a split's writes)", seed,
			len(applied), splits, crashes, between)
		totalApplied += len(applied)
		totalSplits += splits
		totalBetween += between
	}
	if totalApplied == 0 || totalSplits == 0 || totalBetween == 0 {
		t.Fatalf("applied %d, splits %d, crashes between a split's writes %d", totalApplied, totalSplits, totalBetween)
	}
}

// TestContractRestartInProcess is TestRestartInProcess in contract mode (StartNodeContract, its
// restarts ContractNode.restart's).
func TestContractRestartInProcess(t *testing.T) {
	cfg := NodeConfig{ID: 1, Dir: t.TempDir(), Addrs: map[uint64]string{1: "127.0.0.1:1"},
		Opts: Options{Voters: 1, MaxSizePerMsg: 4 << 10, MaxCommittedSizePerReady: 4 << 10, MaxInflightMsgs: 4}}
	c := StartNodeContract(cfg)
	const rounds = 20
	for i := uint64(0); i < rounds; i++ {
		key := "k" + itoa(i)
		put := false
		for try := 0; try < 15 && !put; try++ {
			_, put = c.handle(ReqPropose, EncodeOp(100+i, OpPut, key, "v"+itoa(i)), 2*time.Second)
		}
		if !put {
			t.Fatalf("round %d: Put not answered", i)
		}
		if _, ok := c.handle(ReqDisrupt, EncodeDisrupt(3, 0), time.Second); !ok {
			t.Fatalf("round %d: restart not answered", i)
		}
		for j := uint64(0); j <= i; j++ {
			var v []byte
			ok := false
			for try := uint64(0); try < 60 && !ok; try++ {
				v, ok = c.handle(ReqRead, EncodeRead(100000*(i+1)+100*j+try, "k"+itoa(j)), time.Second)
			}
			if !ok || string(v) != "v"+itoa(j) {
				t.Fatalf("round %d: Read k%d after restart = %q, %v", i, j, v, ok)
			}
		}
	}
	s := c.n.stats.Snapshot()
	if s[StRestartsInProcess] != rounds {
		t.Fatalf("restarts in process %d, want %d", s[StRestartsInProcess], rounds)
	}
	c.n.current().stop()
	t.Logf("%s", FormatStats(s))
}

// TestContractSplitAfterCompaction: a commit-only Ready left unwritten (the durable commit stays
// below the in-memory one), then a snapshot and a compaction at the applied index, above the durable
// commit, whose own write is skipped (as the snapshotter does one time in two), then a split Ready
// with entries, crashed after its first write. That write must hold a commit at least its log's
// start and its snapshot's index (entriesHardState), or the restart refuses the file.
func TestContractSplitAfterCompaction(t *testing.T) {
	boot := &pb.ConfState{Voters: []uint64{1}}
	m := newMember(t, t.TempDir(), 1, boot)
	never := func() bool { return false }
	always := func() bool { return true }
	m.commitWrite = never
	m.rn.Campaign()
	for m.rn.HasReady() {
		m.ready(never, false, -1)
	}
	m.rn.Propose([]byte("a"))
	for m.rn.HasReady() {
		m.ready(never, false, -1)
	}
	applied := m.hs.GetCommit()
	data, _ := durable.Read(m.r.file)
	durableCommit, _, _ := getUint64([]byte(data)[16:])
	if applied < 2 || durableCommit >= applied {
		t.Fatalf("in-memory commit %d, durable commit %d: want the durable one below", applied, durableCommit)
	}
	// the snapshotter: a snapshot and a compaction at the applied index, not written
	m.r.dmu.Lock()
	if err := m.r.storage.CreateSnapshot(applied, boot, []byte("s")); err != nil {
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
		m.ready(always, false, 1)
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
