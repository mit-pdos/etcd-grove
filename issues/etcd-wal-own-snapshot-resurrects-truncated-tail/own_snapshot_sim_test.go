package wal_test

// A randomized simulation of a raft cluster (go.etcd.io/raft/v3 v3.7.0, RawNode) whose nodes
// persist exactly as etcd's raft loop does (server/etcdserver/raft.go: SaveSnap of a received
// snapshot, then Save(HardState, Entries), then MemoryStorage.ApplySnapshot/Append), into
// upstream etcd's real WAL (server/storage/wal, etcd-io/etcd main), and restart exactly as
// etcd's bootstrap does (wal.Open at the newest snapshot, ReadAll, ApplySnapshot,
// SetHardState, Append). Leaders compact aggressively, so lagging followers get snapshots.
// Checks: every applied entry agrees with every other node's at the same index, every new
// leader holds every entry known to be committed, no panic. Counts how often a restart
// resurrected entries the node's memory had discarded, and whether such a node ever led.

import (
	"fmt"
	"io"
	"log"
	"math/rand"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	"go.etcd.io/etcd/server/v3/storage/wal"
	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

type eid struct {
	term uint64
	data string
}

type node struct {
	id       uint64
	dir      string
	rn       *raft.RawNode
	st       *raft.MemoryStorage
	w        walI
	snap     *pb.Snapshot // newest WAL snapshot record (the restart's start)
	applied  uint64
	tail     map[uint64]uint64 // resurrected (index -> term) not yet overwritten
	isLeader bool
	snapRecv bool // n.snap was received from a leader (not taken by n)
}

type sim struct {
	t            *testing.T
	r            *rand.Rand
	nodes        []*node
	ids          []uint64
	queue        []*pb.Message
	isolated     map[uint64]bool
	committed    map[uint64]eid
	maxCommit    uint64
	cfg          simCfg
	propN        int
	trace        []string
	pendingCrash []*node
	seed         int64
	base         string
	soft         bool // log safety violations instead of failing
	violations   []string

	resurrections                       int
	resurrectionsRecv, resurrectionsOwn int
	decreasingLogs                      int
	badLeaders                          int
	badCampaigns                        int
	snapsInstalled                      int
	restartsInTail                      int
	tailOverwritten                     int
}

type simCfg struct {
	n               int
	snapEvery       uint64
	catchup         uint64
	preVote         bool
	checkQuo        bool
	pCrash          float64
	pIsolate        float64
	pDrop           float64
	pCrashAfterSnap float64
	soft            bool
	steps           int
}

var lg = zap.NewNop()

type walI = *wal.WAL

func walCreate(dir string) (walI, error) { return wal.Create(lg, dir, nil) }

func walOpen(dir string, sn *walpb.Snapshot) (walI, error) { return wal.Open(lg, dir, sn) }

// smallSegments makes WAL segments 1 MiB for the test (they are preallocated).
func smallSegments(t *testing.T) {
	old := wal.SegmentSizeBytes
	wal.SegmentSizeBytes = 1 << 20
	t.Cleanup(func() { wal.SegmentSizeBytes = old })
}

func discardLogger() raft.Logger {
	return &raft.DefaultLogger{Logger: log.New(io.Discard, "", 0)}
}

func (s *sim) logf(format string, a ...any) {
	s.trace = append(s.trace, fmt.Sprintf(format, a...))
	if len(s.trace) > 4000 {
		s.trace = s.trace[len(s.trace)-4000:]
	}
}

func (s *sim) fail(format string, a ...any) {
	if s.soft && len(format) > 6 && format[:6] == "SAFETY" {
		v := fmt.Sprintf(format, a...)
		s.violations = append(s.violations, v)
		s.logf("%s", v)
		return
	}
	for _, l := range s.trace {
		s.t.Log(l)
	}
	s.t.Fatalf("seed %d cfg %+v: "+format, append([]any{s.seed, s.cfg}, a...)...)
}

func (s *sim) raftCfg(n *node) *raft.Config {
	return &raft.Config{
		ID:              n.id,
		ElectionTick:    10,
		HeartbeatTick:   1,
		Storage:         n.st,
		MaxSizePerMsg:   1 << 20,
		MaxInflightMsgs: 256,
		PreVote:         s.cfg.preVote,
		CheckQuorum:     s.cfg.checkQuo,
		Logger:          discardLogger(),
		Applied:         n.applied,
	}
}

func walSnapOf(sn *pb.Snapshot) *walpb.Snapshot {
	return &walpb.Snapshot{
		Index:     proto.Uint64(sn.GetMetadata().GetIndex()),
		Term:      proto.Uint64(sn.GetMetadata().GetTerm()),
		ConfState: sn.GetMetadata().GetConfState(),
	}
}

func newSim(t *testing.T, seed int64, cfg simCfg) *sim {
	s := &sim{t: t, r: rand.New(rand.NewSource(seed)), isolated: map[uint64]bool{},
		committed: map[uint64]eid{}, cfg: cfg, seed: seed, soft: cfg.soft}
	for i := 1; i <= cfg.n; i++ {
		s.ids = append(s.ids, uint64(i))
	}
	base, err := os.MkdirTemp("", "walsim")
	if err != nil {
		t.Fatal(err)
	}
	s.base = base
	for _, id := range s.ids {
		n := &node{id: id, dir: filepath.Join(base, strconv.Itoa(int(id)))}
		snap := &pb.Snapshot{Metadata: &pb.SnapshotMetadata{Index: proto.Uint64(1), Term: proto.Uint64(1),
			ConfState: &pb.ConfState{Voters: s.ids}}}
		w, err := walCreate(n.dir)
		if err != nil {
			t.Fatal(err)
		}
		if err := w.SaveSnapshot(walSnapOf(snap)); err != nil {
			t.Fatal(err)
		}
		if err := w.Save(&pb.HardState{Term: proto.Uint64(1), Commit: proto.Uint64(1)}, nil); err != nil {
			t.Fatal(err)
		}
		w.Close()
		n.snap = snap
		s.nodes = append(s.nodes, n)
		s.boot(n)
	}
	return s
}

// boot opens n's WAL at its newest snapshot and rebuilds its MemoryStorage as etcd's
// bootstrap does (server/etcdserver/bootstrap.go, openWALFromSnapshot + bootstrapRaftFromWAL).
func (s *sim) boot(n *node) {
	w, err := walOpen(n.dir, walSnapOf(n.snap))
	if err != nil {
		s.fail("open: %v", err)
	}
	_, hs, ents, err := w.ReadAll()
	if err != nil {
		s.fail("readall: %v", err)
	}
	n.w = w
	n.st = raft.NewMemoryStorage()
	n.st.ApplySnapshot(n.snap)
	n.st.SetHardState(hs)
	n.st.Append(ents)
	n.applied = n.snap.GetMetadata().GetIndex()
	n.isLeader = false
	rn, err := raft.NewRawNode(s.raftCfg(n))
	if err != nil {
		s.fail("rawnode: %v", err)
	}
	n.rn = rn
}

func logOf(st *raft.MemoryStorage) (first uint64, terms []uint64) {
	fi, _ := st.FirstIndex()
	li, _ := st.LastIndex()
	for i := fi - 1; i <= li; i++ {
		tm, err := st.Term(i)
		if err != nil {
			panic(err)
		}
		terms = append(terms, tm)
	}
	return fi - 1, terms
}

func (s *sim) crash(n *node) {
	f0, t0 := logOf(n.st)
	inTail := len(n.tail) > 0
	n.w.Close()
	s.boot(n)
	f1, t1 := logOf(n.st)
	if inTail {
		s.restartsInTail++
	}
	// Resurrected: the restarted log has entries the pre-crash memory did not.
	res := map[uint64]uint64{}
	for j, tm := range t1 {
		i := f1 + uint64(j)
		if i == f1 {
			continue
		}
		if i < f0 || i-f0 >= uint64(len(t0)) || t0[i-f0] != tm {
			res[i] = tm
		}
	}
	if len(res) > 0 {
		s.resurrections++
		if n.snapRecv {
			s.resurrectionsRecv++
		} else {
			s.resurrectionsOwn++
		}
		n.tail = res
		s.logf("RESTART %d resurrected %v (pre %d:%v post %d:%v)", n.id, res, f0, t0, f1, t1)
	} else {
		s.logf("restart %d log %d:%v", n.id, f1, t1)
	}
	for j := 1; j < len(t1); j++ {
		if t1[j] < t1[j-1] {
			s.decreasingLogs++
			break
		}
	}
}

func (s *sim) handle(n *node) {
	for n.rn.HasReady() {
		rd := n.rn.Ready()
		snap := rd.Snapshot
		if !raft.IsEmptySnap(snap) {
			if err := n.w.SaveSnapshot(walSnapOf(snap)); err != nil {
				s.fail("savesnap: %v", err)
			}
			n.snap = snap
			n.snapRecv = true
		}
		hs := rd.HardState
		if hs == nil {
			hs = &pb.HardState{}
		}
		if err := n.w.Save(hs, rd.Entries); err != nil {
			s.fail("save: %v", err)
		}
		if !raft.IsEmptySnap(snap) {
			n.st.ApplySnapshot(snap)
			s.snapsInstalled++
			si := snap.GetMetadata().GetIndex()
			if c, ok := s.committed[si]; ok && c.term != snap.GetMetadata().GetTerm() {
				s.fail("node %d installed snapshot %d/%d, committed term %d", n.id, si, snap.GetMetadata().GetTerm(), c.term)
			}
			n.applied = si
			if len(n.tail) > 0 {
				s.logf("node %d tail %v cleared by snapshot %d", n.id, n.tail, si)
			}
			n.tail = nil
			if s.r.Float64() < s.cfg.pCrashAfterSnap {
				s.pendingCrash = append(s.pendingCrash, n)
			}
		}
		if len(rd.Entries) > 0 || (rd.HardState != nil && !raft.IsEmptyHardState(rd.HardState)) {
			var es []string
			for _, e := range rd.Entries {
				es = append(es, fmt.Sprintf("%d/%d", e.GetIndex(), e.GetTerm()))
			}
			s.logf("  n%d persist hs=(t%d v%d c%d) ents=%v", n.id, rd.HardState.GetTerm(), rd.HardState.GetVote(), rd.HardState.GetCommit(), es)
		}
		n.st.Append(rd.Entries)
		if len(rd.Entries) > 0 && len(n.tail) > 0 {
			lo := rd.Entries[0].GetIndex()
			for i := range n.tail {
				if i >= lo {
					delete(n.tail, i)
				}
			}
			if len(n.tail) == 0 {
				s.tailOverwritten++
			}
		}
		for _, m := range rd.Messages {
			if m.GetType() == pb.MessageType_MsgVote || m.GetType() == pb.MessageType_MsgPreVote {
				if len(n.tail) > 0 {
					s.badCampaigns++
				}
			}
			s.queue = append(s.queue, m)
		}
		for _, e := range rd.CommittedEntries {
			i := e.GetIndex()
			if i <= n.applied {
				continue
			}
			if i != n.applied+1 {
				s.fail("node %d applies %d after %d", n.id, i, n.applied)
			}
			id := eid{e.GetTerm(), string(e.GetData())}
			if c, ok := s.committed[i]; ok && c != id {
				s.fail("SAFETY: node %d applies %d = %v, committed %v", n.id, i, id, c)
			}
			s.committed[i] = id
			s.logf("  n%d apply %d/%d %q", n.id, i, e.GetTerm(), e.GetData())
			if i > s.maxCommit {
				s.maxCommit = i
			}
			n.applied = i
		}
		if rd.SoftState != nil {
			lead := rd.SoftState.RaftState == raft.StateLeader
			if lead != n.isLeader {
				s.logf("  n%d state %v term %d", n.id, rd.SoftState.RaftState, n.rn.Status().GetTerm())
			}
			if lead && !n.isLeader {
				s.checkLeader(n)
			}
			n.isLeader = lead
		}
		n.rn.Advance(rd)
		// Compaction, as etcd's snapshot trigger (applied - snapi > SnapshotCount), with
		// SnapshotCatchUpEntries kept.
		si := n.snap.GetMetadata().GetIndex()
		if n.applied > si && n.applied-si >= s.cfg.snapEvery {
			cs := n.snap.GetMetadata().GetConfState()
			sn, err := n.st.CreateSnapshot(n.applied, cs, nil)
			if err != nil {
				s.fail("createsnap: %v", err)
			}
			if err := n.w.SaveSnapshot(walSnapOf(sn)); err != nil {
				s.fail("savesnap own: %v", err)
			}
			n.snap = sn
			n.snapRecv = false
			if n.applied > s.cfg.catchup {
				ci := n.applied - s.cfg.catchup
				if fi, _ := n.st.FirstIndex(); ci > fi {
					n.st.Compact(ci)
				}
			}
		}
	}
}

func (s *sim) checkLeader(n *node) {
	fi, _ := n.st.FirstIndex()
	li, _ := n.st.LastIndex()
	st := n.rn.Status()
	if len(n.tail) > 0 {
		s.badLeaders++
		s.logf("LEADER %d term %d elected with resurrected tail %v", n.id, st.GetTerm(), n.tail)
	}
	for i := uint64(1); i <= s.maxCommit; i++ {
		c, ok := s.committed[i]
		if !ok || i < fi {
			continue
		}
		if i > li {
			s.fail("SAFETY: leader %d (term %d) lacks committed index %d (last %d)", n.id, st.GetTerm(), i, li)
		}
		tm, _ := n.st.Term(i)
		if tm != c.term {
			s.fail("SAFETY: leader %d (term %d) has term %d at committed index %d (term %d)", n.id, st.GetTerm(), tm, i, c.term)
		}
	}
}

func (s *sim) node(id uint64) *node { return s.nodes[id-1] }

func (s *sim) step() {
	x := s.r.Float64()
	switch {
	case x < s.cfg.pCrash:
		n := s.nodes[s.r.Intn(len(s.nodes))]
		s.crash(n)
	case x < s.cfg.pCrash+s.cfg.pIsolate:
		id := s.ids[s.r.Intn(len(s.ids))]
		s.isolated[id] = !s.isolated[id]
	case x < 0.10 && len(s.queue) > 0:
		i := s.r.Intn(len(s.queue))
		s.queue = append(s.queue[:i], s.queue[i+1:]...)
	case x < 0.55 && len(s.queue) > 0:
		i := s.r.Intn(len(s.queue))
		m := s.queue[i]
		s.queue = append(s.queue[:i], s.queue[i+1:]...)
		if s.isolated[m.GetFrom()] || s.isolated[m.GetTo()] || s.r.Float64() < s.cfg.pDrop {
			return
		}
		to := s.node(m.GetTo())
		if m.GetType() == pb.MessageType_MsgSnap {
			s.logf("deliver snap %d->%d idx %d term %d", m.GetFrom(), m.GetTo(), m.GetSnapshot().GetMetadata().GetIndex(), m.GetSnapshot().GetMetadata().GetTerm())
		}
		if m.GetType() == pb.MessageType_MsgVote {
			s.logf("deliver vote %d->%d term %d last %d/%d", m.GetFrom(), m.GetTo(), m.GetTerm(), m.GetIndex(), m.GetLogTerm())
		}
		if m.GetType() == pb.MessageType_MsgVoteResp {
			s.logf("deliver voteresp %d->%d term %d reject %v", m.GetFrom(), m.GetTo(), m.GetTerm(), m.GetReject())
		}
		if t := m.GetType(); t == pb.MessageType_MsgApp || t == pb.MessageType_MsgAppResp || t == pb.MessageType_MsgHeartbeat {
			var es []string
			for _, e := range m.GetEntries() {
				es = append(es, fmt.Sprintf("%d/%d", e.GetIndex(), e.GetTerm()))
			}
			s.logf("deliver %v %d->%d term %d idx %d logterm %d commit %d reject %v hint %d ents %v", t, m.GetFrom(), m.GetTo(), m.GetTerm(), m.GetIndex(), m.GetLogTerm(), m.GetCommit(), m.GetReject(), m.GetRejectHint(), es)
		}
		_ = to.rn.Step(m)
		if m.GetType() == pb.MessageType_MsgSnap {
			// etcd reports snapshot status after sending; report success to the sender.
			s.node(m.GetFrom()).rn.ReportSnapshot(m.GetTo(), raft.SnapshotFinish)
		}
	case x < 0.92:
		n := s.nodes[s.r.Intn(len(s.nodes))]
		n.rn.Tick()
	default:
		n := s.nodes[s.r.Intn(len(s.nodes))]
		s.propN++
		_ = n.rn.Propose([]byte(fmt.Sprintf("p%d", s.propN)))
	}
	for _, n := range s.nodes {
		s.handle(n)
	}
	for len(s.pendingCrash) > 0 {
		n := s.pendingCrash[0]
		s.pendingCrash = s.pendingCrash[1:]
		s.crash(n)
		s.handle(n)
	}
}

func runSim(t *testing.T, seed int64, cfg simCfg) (s *sim, panicked any) {
	defer func() {
		if r := recover(); r != nil {
			panicked = r
		}
	}()
	s = newSim(t, seed, cfg)
	defer func() {
		for _, n := range s.nodes {
			if n.w != nil {
				n.w.Close()
			}
		}
		os.RemoveAll(s.base)
	}()
	for i := 0; i < cfg.steps; i++ {
		s.step()
	}
	return s, nil
}

// TestRaftWALSimulation runs the randomized simulation; it is skipped unless WALSIM_SEEDS is
// set (e.g. WALSIM_SEEDS=3000; TMPDIR=/dev/shm makes it fast).
func TestRaftWALSimulation(t *testing.T) {
	seeds := 0
	if v := os.Getenv("WALSIM_SEEDS"); v != "" {
		seeds, _ = strconv.Atoi(v)
	}
	if seeds == 0 {
		t.Skip("set WALSIM_SEEDS to run the randomized simulation")
	}
	smallSegments(t)
	seed0 := 0
	if v := os.Getenv("SEED0"); v != "" {
		seed0, _ = strconv.Atoi(v)
	}
	tot := map[string]int{}
	printed := false
	for seed := seed0; seed < seed0+seeds; seed++ {
		for ci, cfg := range []simCfg{
			{n: 3, snapEvery: 2, catchup: 0, pCrash: 0.01, pIsolate: 0.01, pDrop: 0.2, pCrashAfterSnap: 0.5, steps: 4000},
			{n: 3, snapEvery: 3, catchup: 1, preVote: true, checkQuo: true, pCrash: 0.01, pIsolate: 0.02, pDrop: 0.1, pCrashAfterSnap: 0.5, steps: 4000},
			{n: 5, snapEvery: 2, catchup: 0, pCrash: 0.01, pIsolate: 0.02, pDrop: 0.2, pCrashAfterSnap: 0.5, steps: 4000},
		} {
			cfg.soft = true
			s, p := runSim(t, int64(seed), cfg)
			bad := false
			if p != nil {
				tot["panics"]++
				bad = true
				if tot["panics"] <= 5 {
					t.Logf("seed %d cfg#%d: panic: %v (violations before: %d)", seed, ci, p, len(s.violations))
				}
			}
			if len(s.violations) > 0 {
				tot["runsWithViolation"]++
				bad = true
				if tot["runsWithViolation"] <= 5 {
					t.Logf("seed %d cfg#%d: first violation: %s (resurrections recv %d own %d)", seed, ci, s.violations[0], s.resurrectionsRecv, s.resurrectionsOwn)
				}
				if s.resurrections == 0 {
					tot["violationsWithoutResurrection"]++
				}
			}
			if bad && !printed && os.Getenv("TRACE") != "" {
				printed = true
				for _, l := range s.trace {
					t.Log(l)
				}
			}
			tot["runs"]++
			tot["resurrections"] += s.resurrections
			tot["resurrectionsRecv"] += s.resurrectionsRecv
			tot["resurrectionsOwn"] += s.resurrectionsOwn
			tot["decreasingLogs"] += s.decreasingLogs
			tot["badLeaders"] += s.badLeaders
			tot["badCampaigns"] += s.badCampaigns
			tot["snapsInstalled"] += s.snapsInstalled
			tot["tailOverwritten"] += s.tailOverwritten
			tot["maxCommit"] += int(s.maxCommit)
		}
	}
	t.Logf("totals over seeds [%d,%d) x 3 configs: %v", seed0, seed0+seeds, tot)
	if tot["runsWithViolation"] > 0 || tot["panics"] > 0 {
		t.Errorf("%d runs with safety violations, %d panics", tot["runsWithViolation"], tot["panics"])
	}
}
