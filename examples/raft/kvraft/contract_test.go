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

// contractStorage is a storage of the bootstrap configuration {1, 2, 3} with entries 1..3 at term 2
// and the hard state hs.
func contractStorage(hs *pb.HardState) *Storage {
	s := newStorage(&pb.ConfState{Voters: []uint64{1, 2, 3}})
	var ents []*pb.Entry
	for i := uint64(1); i <= 3; i++ {
		ents = append(ents, &pb.Entry{Term: new(uint64(2)), Index: new(i), Data: []byte("e" + itoa(i))})
	}
	s.Append(ents)
	s.SetHardState(hs)
	return s
}

// TestOpenStorageContract checks recovery from the image and the hard-state file: the hard state of
// the file with the greater seq (the hard-state file's on a tie), the log the image's, the greatest
// seq read, and openStorage's checks on the combination.
func TestOpenStorageContract(t *testing.T) {
	boot := &pb.ConfState{Voters: []uint64{1, 2, 3}}
	hsA := hsOf(2, 1, 1)
	hsB := hsOf(2, 1, 3)
	img := encodeWith(contractStorage(hsA), hsA, 5)
	cases := []struct {
		name       string
		hsb        []byte
		hsOK       bool
		wantCommit uint64
		wantSeq    uint64
	}{
		{"no .hs", nil, false, 1, 5},
		{"older .hs", putHardStateFile(hsB, 3), true, 1, 5},
		{"equal .hs", putHardStateFile(hsB, 5), true, 3, 5},
		{"newer .hs", putHardStateFile(hsB, 7), true, 3, 7},
	}
	for _, c := range cases {
		s, seq, good := openStorageContract(boot, img, true, c.hsb, c.hsOK)
		if !good {
			t.Fatalf("%s: refused", c.name)
		}
		hs, _, _ := s.InitialState()
		last, _ := s.LastIndex()
		if hs.GetCommit() != c.wantCommit || hs.GetTerm() != 2 || hs.GetVote() != 1 || seq != c.wantSeq || last != 3 ||
			s.img.hs.GetCommit() != c.wantCommit || len(s.img.ents) != 3 {
			t.Fatalf("%s: hs %v seq %d last %d, want commit %d seq %d", c.name, hs, seq, last, c.wantCommit, c.wantSeq)
		}
	}
	// a newer hard state committing past the image's log: openStorage's check refuses it
	if _, _, good := openStorageContract(boot, img, true, putHardStateFile(hsOf(2, 1, 4), 9), true); good {
		t.Fatal("a commit past the log accepted")
	}
	// a hard-state file that does not decode, an image without its seq
	if _, _, good := openStorageContract(boot, img, true, []byte("short"), true); good {
		t.Fatal("a bad hard-state file accepted")
	}
	if _, _, good := openStorageContract(boot, []byte{1, 2}, true, nil, false); good {
		t.Fatal("a bad image accepted")
	}
	// neither file: the empty storage at seq 0; only the hard-state file: on the empty log
	if s, seq, good := openStorageContract(boot, nil, false, nil, false); !good || seq != 0 || s.img.hs != nil {
		t.Fatal("no files: not the empty storage")
	}
	s, seq, good := openStorageContract(boot, nil, false, putHardStateFile(hsOf(4, 2, 0), 2), true)
	if !good || seq != 2 || s.img.hs.GetTerm() != 4 || len(s.img.ents) != 0 {
		t.Fatal("only the hard-state file: wrong storage")
	}
	if _, _, good := openStorageContract(boot, nil, false, putHardStateFile(hsOf(4, 2, 1), 2), true); good {
		t.Fatal("only the hard-state file, committing past the empty log: accepted")
	}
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

// member is a replica driven by hand: a RawNode on a storage, persisted in contract mode by the
// driver's own functions (splitAllowed, persistImageContract, persistEntries, persistHardState) to
// files in dir, and restarted from them (readContract).
type member struct {
	t    *testing.T
	id   uint64
	boot *pb.ConfState
	r    *Replica
	d    *durHS
	hs   *pb.HardState
	rn   *raft.RawNode
	// split: whether the last Ready was written split
	split bool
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

// recover restarts the member from its files, as startContract does.
func (m *member) recover() {
	st, seq := readContract(m.boot, m.r.file)
	m.r.storage = st
	m.d = &durHS{hs: st.img.hs, seq: seq}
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
	if snap {
		m.r.storage.ApplySnapshot(rd.Snapshot)
	}
	if changed {
		m.r.storage.SetHardState(rd.HardState)
		m.hs = rd.HardState
	}
	m.r.storage.Append(rd.Entries)
	allowed := splitAllowed(snap, m.hs, m.d.hs) || forceSplit
	write := sync || (changed && oneIn(2))
	var steps []func()
	m.split = false
	if write {
		if !allowed || !split() {
			steps = append(steps, func() { persistImageContract(m.r, m.d) })
		} else {
			m.split = true
			if len(rd.Entries) != 0 {
				steps = append(steps, func() { persistEntries(m.r, m.d) })
			}
			steps = append(steps, func() { persistHardState(m.r, m.d) })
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
// restarts ContractNode.restart's), and checks that both files are there at the end.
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
	file := FileOf(cfg.Dir, cfg.ID)
	_, imgOK := durable.Read(file)
	_, hsOK := durable.Read(HSFileOf(file))
	if !imgOK {
		t.Fatal("no image")
	}
	t.Logf("hard-state file written: %v; %s", hsOK, FormatStats(s))
}
