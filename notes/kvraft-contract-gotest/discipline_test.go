package raft

// Scratch test (kvraft storage-strictness investigation, not for upstream).
//
// Drop into the raft fork's root; `go test -run Discipline`.
//
// Persistence disciplines: what a node's durable state (disk: whole log, one
// HardState record) holds after a crash at a Ready. Raft's README step 1 says
// "Entries first, then HardState"; atomic only "if persistent storage supports
// atomic writes". Step 2: no message of a Ready is sent before its HardState is
// durable. So a crash between the two writes keeps the Ready's entries, loses
// whatever its HardState changed, and loses all its messages. The disciplines
// differ in which Readys may be torn this way and what the torn write keeps:
//
//   - kvraft: one atomic image per Ready with entries, a snapshot or a term/vote
//     change (a crash lands before or after it); commit-only Readys never written.
//   - torn: any Ready with entries may be torn, the whole HardState lost
//     (tier 1 and tier 2 together; the original test's discipline).
//   - torn-commit (tier 1 only): a Ready with entries whose term and vote equal
//     the durable ones may be torn (its commit is lost); a Ready changing the
//     term or vote is written atomically.
//   - t2-vote: (tier 2) a Ready with entries that changes the vote but not the
//     term may be torn: entries kept, vote lost, commit kept.
//   - t2-vote+commit: as t2-vote, the commit lost too (the whole HardState).
//   - t2-term: a Ready with entries that changes the term may be torn: entries
//     kept, term and vote lost, commit kept.
//   - t2-term+commit: as t2-term, the commit lost too (the whole HardState).
//   - t2-only+commit: t2-vote+commit and t2-term+commit together.
//   - CONTROL-send-early (outside the README contract, does not count): a Ready
//     granting a vote sends its messages (the MsgVoteResp) before its HardState
//     is durable, then may be torn (whole HardState lost): a node can vote twice
//     in a term. Shows the search finds splits when they exist.
//
// Every discipline also has background atomic crashes (before the write, after
// the write but before sending) and crashes between Readys, and optionally
// (kvraft's worst case) never writes a commit-only HardState.
//
// Safety check: no index applied (CommittedEntries) with two different entries,
// by any nodes at any time. A raft panic is recorded separately.

import (
	"fmt"

	"math/rand"
	"os"
	"sort"
	"strconv"
	"strings"
	"testing"

	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/raft/v3/raftpb"
)

type disk struct {
	ents []*pb.Entry // from index 1
	hs   *pb.HardState
}

func (d *disk) appendEnts(es []*pb.Entry) {
	if len(es) == 0 {
		return
	}
	i := es[0].GetIndex()
	d.ents = append(append([]*pb.Entry(nil), d.ents[:i-1]...), es...)
}

// ---------------------------------------------------------------------------
// The original scenario (the issue's test), plus a tier-2 variant.

func runDiscipline(t *testing.T, discipline string, crashAfterWrite bool, termBump bool) (split bool, note string) {
	type member struct {
		rn        *RawNode
		s         *MemoryStorage
		committed map[uint64]*pb.Entry
	}
	cfg := func(id uint64, s *MemoryStorage) *Config {
		c := newTestConfig(id, 10, 1, s)
		c.PreVote = true
		c.CheckQuorum = true
		return c
	}
	ms := map[uint64]*member{}
	for id := uint64(1); id <= 5; id++ {
		s := newTestMemoryStorage(withPeers(1, 2, 3))
		rn, err := NewRawNode(cfg(id, s))
		if err != nil {
			t.Fatal(err)
		}
		ms[id] = &member{rn: rn, s: s, committed: map[uint64]*pb.Entry{}}
	}
	d := &disk{hs: &pb.HardState{}}
	latest := &pb.HardState{}

	side := map[uint64]int{}
	crash := false
	stabilize := func() {
		for busy := true; busy; {
			busy = false
			var msgs []*pb.Message
			for id := uint64(1); id <= 5; id++ {
				m := ms[id]
				if !m.rn.HasReady() {
					continue
				}
				busy = true
				rd := m.rn.Ready()
				if id == 1 {
					prev := latest
					if !IsEmptyHardState(rd.HardState) {
						latest = rd.HardState
					}
					write := len(rd.Entries) > 0 || !IsEmptySnap(rd.Snapshot) ||
						MustSync(latest, prev, 0)
					isCrash := crash && len(rd.Entries) > 0
					tv := latest.GetTerm() != d.hs.GetTerm() || latest.GetVote() != d.hs.GetVote()
					switch discipline {
					case "kvraft":
						if write && (!isCrash || crashAfterWrite) {
							d.appendEnts(rd.Entries)
							d.hs = latest
						}
					case "torn":
						d.appendEnts(rd.Entries)
						if !isCrash {
							d.hs = latest
						}
					}
					if isCrash {
						crash = false
						s := newTestMemoryStorage(withPeers(1, 2, 3))
						if err := s.Append(d.ents); err != nil {
							t.Fatal(err)
						}
						if err := s.SetHardState(d.hs); err != nil {
							t.Fatal(err)
						}
						note = fmt.Sprintf("node 1 crashed at Ready hs=%v (term/vote change vs durable: %v) (+%d entries), restarted: term %d, commit %d, last index %d",
							DescribeHardState(latest), tv, len(rd.Entries), d.hs.GetTerm(), d.hs.GetCommit(), lastIdx(d.ents))
						latest = d.hs
						rn, err := NewRawNode(cfg(1, s))
						if err != nil {
							t.Fatal(err)
						}
						m.rn, m.s = rn, s
						m.committed = map[uint64]*pb.Entry{}
						continue
					}
				}
				if !IsEmptyHardState(rd.HardState) {
					_ = m.s.SetHardState(rd.HardState)
				}
				_ = m.s.Append(rd.Entries)
				msgs = append(msgs, rd.Messages...)
				for _, e := range rd.CommittedEntries {
					m.committed[e.GetIndex()] = e
					if e.GetType() == pb.EntryConfChange {
						cc := &pb.ConfChange{}
						if err := proto.Unmarshal(e.GetData(), cc); err != nil {
							t.Fatal(err)
						}
						m.rn.ApplyConfChange(cc)
					}
				}
				m.rn.Advance(rd)
			}
			for _, msg := range msgs {
				if side[msg.GetFrom()] == side[msg.GetTo()] {
					_ = ms[msg.GetTo()].rn.Step(msg)
				}
			}
		}
	}

	if err := ms[3].rn.Campaign(); err != nil {
		t.Fatal(err)
	}
	stabilize()
	side[1] = 1
	for _, id := range []uint64{4, 5} {
		cc := &pb.ConfChange{Type: pb.ConfChangeAddNode.Enum(), NodeId: new(id)}
		if err := ms[3].rn.ProposeConfChange(cc); err != nil {
			t.Fatal(err)
		}
		stabilize()
	}
	leader, other := uint64(3), uint64(2)
	if termBump {
		// Node 2 takes over at a higher term while node 1 is away, so that
		// node 1's first Ready after reconnecting raises its term and
		// carries the entries (and the commit): the tier-2 Ready.
		ms[3].rn.TransferLeader(2)
		stabilize()
		if ms[2].rn.raft.state != StateLeader {
			t.Fatalf("transfer failed: node 2 %v", ms[2].rn.raft.state)
		}
		leader, other = 2, 3
	}
	side[1] = 0
	crash = true
	ms[leader].rn.Tick()
	stabilize()
	if crash {
		t.Fatal("node 1 did not crash")
	}

	// Partition {1, other} | the leader with two of 4, 5 ... : node 1 and one
	// old voter of {1,2,3} on one side, the leader's majority of 5 on the other.
	side[1], side[other] = 1, 1
	if err := ms[leader].rn.Propose([]byte("y")); err != nil {
		t.Fatal(err)
	}
	stabilize()
	for i := 0; i < 20; i++ {
		ms[other].rn.Tick()
		stabilize()
	}
	_ = ms[1].rn.Campaign()
	stabilize()
	note += fmt.Sprintf("; node 1 state %v term %d, voters %v", ms[1].rn.raft.state, ms[1].rn.raft.Term, ms[1].rn.raft.trk.Voters.IDs())
	for i := uint64(1); i <= 10; i++ {
		e1, ok1 := ms[1].committed[i]
		el, okl := ms[leader].committed[i]
		if ok1 && okl && entrySig(e1) != entrySig(el) {
			return true, note + fmt.Sprintf("; index %d: node %d %s, node 1 %s", i, leader, entrySig(el), entrySig(e1))
		}
	}
	return false, note
}

func lastIdx(es []*pb.Entry) uint64 {
	if len(es) == 0 {
		return 0
	}
	return es[len(es)-1].GetIndex()
}

func entrySig(e *pb.Entry) string {
	return fmt.Sprintf("%d/%d %v %q", e.GetTerm(), e.GetIndex(), e.GetType(), e.GetData())
}

func TestStorageDiscipline(t *testing.T) {
	for _, tc := range []struct {
		name       string
		discipline string
		after      bool
		termBump   bool
	}{
		{"kvraft-crash-before-write", "kvraft", false, false},
		{"kvraft-crash-after-write", "kvraft", true, false},
		{"torn-entries-without-hardstate", "torn", false, false},
		{"termbump/kvraft-crash-before-write", "kvraft", false, true},
		{"termbump/kvraft-crash-after-write", "kvraft", true, true},
		{"termbump/torn-entries-without-hardstate", "torn", false, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			split, note := runDiscipline(t, tc.discipline, tc.after, tc.termBump)
			t.Log(note)
			if split {
				t.Errorf("SPLIT: an index committed with two different entries")
			}
		})
	}
}

// ---------------------------------------------------------------------------
// Randomized search.

type tornMode struct {
	name string
	// eligible: may a crash between the entry write and the HardState write
	// happen at this Ready? (entries present; tv: the Ready's HardState
	// changes the term or vote relative to the durable one; tc: the term.)
	eligible func(nents int, termCh, voteCh bool) bool
	// what the torn write keeps of the new HardState
	keepCommit bool
	sendEarly  bool // CONTROL: messages sent before the HardState is durable
}

var tornModes = []tornMode{
	{name: "kvraft", eligible: func(int, bool, bool) bool { return false }},
	{name: "torn", eligible: func(n int, _, _ bool) bool { return n > 0 }},
	{name: "torn-commit", eligible: func(n int, tc, vc bool) bool { return n > 0 && !tc && !vc }},
	{name: "t2-vote", eligible: func(n int, tc, vc bool) bool { return n > 0 && !tc && vc }, keepCommit: true},
	{name: "t2-vote+commit", eligible: func(n int, tc, vc bool) bool { return n > 0 && !tc && vc }},
	{name: "t2-term", eligible: func(n int, tc, _ bool) bool { return n > 0 && tc }, keepCommit: true},
	{name: "t2-term+commit", eligible: func(n int, tc, _ bool) bool { return n > 0 && tc }},
	{name: "t2-only+commit", eligible: func(n int, tc, vc bool) bool { return n > 0 && (tc || vc) }},
	{name: "CONTROL-send-early", eligible: nil, sendEarly: true}, // Readys granting a vote
}

type snode struct {
	id     uint64
	rn     *RawNode
	s      *MemoryStorage
	d      *disk
	leader bool
	term   uint64
}

type searchParams struct {
	n           int // nodes
	init        []uint64
	steps       int
	preVote     bool
	checkQuorum bool
	unsyncedCC  bool // commit-only HardStates never written
	pTorn       float64
	maxTorn     int  // torn crashes per run at most
	bgCrash     bool // background atomic crashes and crashes between Readys
	term1       bool // every node starts with a durable term 1 (no term-0 panic)
}

type searchResult struct {
	split     bool
	panicked  string
	step      int
	detail    string
	trace     []string
	torn      int // torn crashes taken
	tornElig  int // eligible Readys seen
	maxCommit uint64
	elections int
}

func runSearch(mode tornMode, p searchParams, seed int64) (res searchResult) {
	rng := rand.New(rand.NewSource(seed))
	logf := func(format string, args ...any) {
		res.trace = append(res.trace, fmt.Sprintf("[%d] ", res.step)+fmt.Sprintf(format, args...))
	}
	cfg := func(id uint64, s *MemoryStorage) *Config {
		c := newTestConfig(id, 10, 1, s)
		c.PreVote = p.preVote
		c.CheckQuorum = p.checkQuorum
		c.Logger = discardLogger
		return c
	}
	nodes := map[uint64]*snode{}
	ids := []uint64{}
	newRN := func(nd *snode) {
		s := newTestMemoryStorage(withPeers(p.init...))
		if err := s.Append(nd.d.ents); err != nil {
			panic(err)
		}
		if err := s.SetHardState(proto.Clone(nd.d.hs).(*pb.HardState)); err != nil {
			panic(err)
		}
		rn, err := NewRawNode(cfg(nd.id, s))
		if err != nil {
			panic(err)
		}
		nd.rn, nd.s, nd.leader = rn, s, false
	}
	for i := 1; i <= p.n; i++ {
		id := uint64(i)
		nd := &snode{id: id, d: &disk{hs: &pb.HardState{}}}
		if p.term1 {
			nd.d.hs = &pb.HardState{Term: new(uint64(1))}
		}
		newRN(nd)
		nodes[id] = nd
		ids = append(ids, id)
	}
	applied := map[uint64]string{}   // index -> sig
	appliedBy := map[uint64]string{} // index -> "node N (leader of term T)"
	var net []*pb.Message
	side := map[uint64]int{}
	propN := 0
	stop := false

	defer func() {
		if r := recover(); r != nil {
			res.panicked = fmt.Sprint(r)
			logf("PANIC: %v", r)
		}
	}()

	crash := func(nd *snode, why string) {
		logf("node %d CRASH (%s); restart: term %d vote %d commit %d last %d",
			nd.id, why, nd.d.hs.GetTerm(), nd.d.hs.GetVote(), nd.d.hs.GetCommit(), lastIdx(nd.d.ents))
		newRN(nd)
	}
	send := func(msgs []*pb.Message) {
		for _, m := range msgs {
			if m.GetTo() == m.GetFrom() {
				continue
			}
			net = append(net, m)
		}
	}
	handleReady := func(nd *snode) {
		rd := nd.rn.Ready()
		if rd.SoftState != nil {
			isL := rd.SoftState.RaftState == StateLeader
			if isL && !nd.leader {
				res.elections++
				logf("node %d LEADER term %d (voters %v)", nd.id, nd.rn.raft.Term, nd.rn.raft.trk.Voters.IDs())
			}
			nd.leader = isL
		}
		hs := nd.d.hs
		newHS := hs
		if !IsEmptyHardState(rd.HardState) {
			newHS = rd.HardState
		}
		termCh := newHS.GetTerm() != hs.GetTerm()
		voteCh := !termCh && newHS.GetVote() != hs.GetVote()
		commitOnly := !termCh && !voteCh && len(rd.Entries) == 0 && IsEmptySnap(rd.Snapshot)
		var elig bool
		if !mode.sendEarly {
			elig = mode.eligible(len(rd.Entries), termCh, voteCh)
		} else {
			// the control tears Readys that grant a vote to another node
			v := newHS.GetVote()
			elig = v != 0 && v != nd.id && (termCh || v != hs.GetVote())
		}
		if elig {
			res.tornElig++
			if res.torn < p.maxTorn && rng.Float64() < p.pTorn {
				res.torn++
				if mode.sendEarly {
					send(rd.Messages)
				}
				nd.d.appendEnts(rd.Entries)
				if mode.keepCommit && newHS.GetCommit() > hs.GetCommit() {
					nd.d.hs = &pb.HardState{Term: new(hs.GetTerm()), Vote: new(hs.GetVote()), Commit: new(newHS.GetCommit())}
				}
				crash(nd, fmt.Sprintf("TORN at Ready hs=%s +%d entries [%d..%d]: kept entries, HardState now %s",
					DescribeHardState(newHS), len(rd.Entries), firstIdx(rd.Entries), lastIdx(rd.Entries), DescribeHardState(nd.d.hs)))
				return
			}
		}
		r := rng.Float64()
		if !p.bgCrash {
			r = 1
		}
		if r < 0.01 {
			crash(nd, "atomic, before write")
			return
		}
		if !(commitOnly && p.unsyncedCC) {
			nd.d.appendEnts(rd.Entries)
			nd.d.hs = newHS
		}
		if r < 0.02 {
			crash(nd, "atomic, after write, before send")
			return
		}
		if !IsEmptyHardState(rd.HardState) {
			_ = nd.s.SetHardState(rd.HardState)
		}
		_ = nd.s.Append(rd.Entries)
		send(rd.Messages)
		for _, e := range rd.CommittedEntries {
			sig := entrySig(e)
			if prev, ok := applied[e.GetIndex()]; ok && prev != sig {
				res.split = true
				res.detail = fmt.Sprintf("index %d: %s applied %s; node %d (term %d) applied %s",
					e.GetIndex(), appliedBy[e.GetIndex()], prev, nd.id, nd.rn.raft.Term, sig)
				logf("SPLIT %s", res.detail)
				stop = true
			} else if !ok {
				applied[e.GetIndex()] = sig
				appliedBy[e.GetIndex()] = fmt.Sprintf("node %d (term %d)", nd.id, nd.rn.raft.Term)
				logf("node %d applies %s", nd.id, sig)
				if e.GetIndex() > res.maxCommit {
					res.maxCommit = e.GetIndex()
				}
			}
			if e.GetType() == pb.EntryConfChange {
				cc := &pb.ConfChange{}
				if err := proto.Unmarshal(e.GetData(), cc); err != nil {
					panic(err)
				}
				nd.rn.ApplyConfChange(cc)
			}
		}
		nd.rn.Advance(rd)
	}
	readyAll := func() {
		order := rng.Perm(len(ids))
		for _, i := range order {
			nd := nodes[ids[i]]
			if nd.rn.HasReady() {
				handleReady(nd)
			}
		}
	}

	for res.step = 0; res.step < p.steps && !stop; res.step++ {
		x := rng.Intn(100)
		switch {
		case x < 20: // process Readys
			readyAll()
		case x < 30: // process the Readys of some nodes only
			for _, i := range rng.Perm(len(ids)) {
				if nd := nodes[ids[i]]; rng.Intn(2) == 0 && nd.rn.HasReady() {
					handleReady(nd)
				}
			}
		case x < 60: // deliver / drop / duplicate network messages
			k := rng.Intn(4) + 1
			if rng.Intn(5) == 0 {
				k = len(net) // bulk
			}
			for ; k > 0 && len(net) > 0; k-- {
				i := rng.Intn(len(net))
				m := net[i]
				dup := rng.Float64() < 0.05
				if !dup {
					net[i] = net[len(net)-1]
					net = net[:len(net)-1]
				}
				if rng.Float64() < 0.05 || side[m.GetFrom()] != side[m.GetTo()] {
					continue
				}
				if dup {
					m = proto.Clone(m).(*pb.Message)
				}
				_ = nodes[m.GetTo()].rn.Step(m)
			}
		case x < 78: // tick
			if rng.Intn(3) == 0 {
				for _, id := range ids {
					nodes[id].rn.Tick()
				}
			} else {
				nodes[ids[rng.Intn(len(ids))]].rn.Tick()
			}
		case x < 84: // propose data (at a leader if there is one, often)
			nd := nodes[ids[rng.Intn(len(ids))]]
			for _, id := range ids {
				if nodes[id].leader && rng.Intn(2) == 0 {
					nd = nodes[id]
				}
			}
			propN++
			_ = nd.rn.Propose([]byte("v" + strconv.Itoa(propN)))
		case x < 88: // conf change
			var nd *snode
			for _, id := range ids {
				if nodes[id].leader {
					nd = nodes[id]
				}
			}
			if nd == nil {
				nd = nodes[ids[rng.Intn(len(ids))]]
			}
			target := ids[rng.Intn(len(ids))]
			typ := pb.ConfChangeAddNode
			voters := nd.rn.raft.trk.Voters.IDs()
			if _, in := voters[target]; in && len(voters) > 2 && rng.Intn(3) == 0 {
				typ = pb.ConfChangeRemoveNode
			}
			_ = nd.rn.ProposeConfChange(&pb.ConfChange{Type: typ.Enum(), NodeId: new(target)})
		case x < 91: // campaign
			_ = nodes[ids[rng.Intn(len(ids))]].rn.Campaign()
		case x < 95: // partition change
			if rng.Intn(3) == 0 {
				side = map[uint64]int{}
			} else {
				side = map[uint64]int{}
				for _, id := range ids {
					side[id] = rng.Intn(2)
				}
			}
		case x < 96 && p.bgCrash: // crash between Readys
			nd := nodes[ids[rng.Intn(len(ids))]]
			if !nd.rn.HasReady() {
				crash(nd, "between Readys")
			}
		default: // leadership transfer
			for _, id := range ids {
				if nodes[id].leader && rng.Intn(2) == 0 {
					nodes[id].rn.TransferLeader(ids[rng.Intn(len(ids))])
				}
			}
		}
	}
	// Heal and let everything settle, so divergence surfaces as applies.
	side = map[uint64]int{}
	for k := 0; k < 300 && !stop; k++ {
		readyAll()
		for len(net) > 0 && !stop {
			m := net[0]
			net = net[1:]
			_ = nodes[m.GetTo()].rn.Step(m)
		}
		if k%3 == 0 {
			for _, id := range ids {
				nodes[id].rn.Tick()
			}
		}
		res.step++
	}
	return res
}

func firstIdx(es []*pb.Entry) uint64 {
	if len(es) == 0 {
		return 0
	}
	return es[0].GetIndex()
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil {
		return v
	}
	return def
}

// DISCIPLINE_SEEDS (default 300) seeds per configuration; DISCIPLINE_STEPS
// (default 600) steps per run; DISCIPLINE_MODES a comma-separated subset.
func TestDisciplineSearch(t *testing.T) {
	seeds := envInt("DISCIPLINE_SEEDS", 300)
	steps := envInt("DISCIPLINE_STEPS", 600)
	var only map[string]bool
	if v := os.Getenv("DISCIPLINE_MODES"); v != "" {
		only = map[string]bool{}
		for _, m := range strings.Split(v, ",") {
			only[m] = true
		}
	}
	type clus struct {
		name string
		n    int
		init []uint64
	}
	clusters := []clus{
		{"n5-init123", 5, []uint64{1, 2, 3}},
		{"n5-init12345", 5, []uint64{1, 2, 3, 4, 5}},
		{"n3-init12", 3, []uint64{1, 2}},
		{"n3-init123", 3, []uint64{1, 2, 3}},
	}
	for _, mode := range tornModes {
		if only != nil && !only[mode.name] {
			continue
		}
		mode := mode
		t.Run(mode.name, func(t *testing.T) {
			t.Parallel()
			var lines []string
			for _, c := range clusters {
				splitsU, splitsS := 0, 0
				splits, panics, torn, elig, elections := 0, 0, 0, 0, 0
				var best, bestPanic *searchResult
				var bestPanicSeed int64
				var bestSeed int64
				var bestP searchParams
				var commits uint64
				panicMsgs := map[string]int{}
				for s := 0; s < seeds; s++ {
					seed := int64(s)
					p := searchParams{
						n: c.n, init: c.init, steps: steps,
						preVote:     s%4 < 2,
						checkQuorum: s%2 == 0,
						unsyncedCC:  (s/4)%2 == 0,
						pTorn:       []float64{0.2, 0.5, 1.0}[(s/8)%3],
						maxTorn:     []int{1, 2, 4}[(s/24)%3],
						bgCrash:     (s/72)%2 == 0,
						term1:       (s/144)%2 == 1,
					}
					r := runSearch(mode, p, seed)
					torn += r.torn
					elig += r.tornElig
					elections += r.elections
					commits += r.maxCommit
					if r.panicked != "" {
						panics++
						k := r.panicked
						if len(k) > 60 {
							k = k[:60]
						}
						panicMsgs[k]++
						if bestPanic == nil || r.step < bestPanic.step {
							rr := r
							bestPanic, bestPanicSeed = &rr, seed
						}
					}
					if r.split {
						if p.unsyncedCC {
							splitsU++
						} else {
							splitsS++
						}
						splits++
						if best == nil || r.step < best.step {
							rr := r
							best, bestSeed, bestP = &rr, seed, p
						}
					}
				}
				line := fmt.Sprintf("%-20s %-13s seeds=%d splits=%d (unsyncedCC %d, synced %d) panics=%d tornCrashes=%d eligibleReadys=%d elections=%d avgMaxCommit=%.1f",
					mode.name, c.name, seeds, splits, splitsU, splitsS, panics, torn, elig, elections, float64(commits)/float64(seeds))
				lines = append(lines, line)
				pk := []string{}
				for k, v := range panicMsgs {
					pk = append(pk, fmt.Sprintf("    panic x%d: %s", v, k))
				}
				sort.Strings(pk)
				lines = append(lines, pk...)
				if bestPanic != nil {
					lines = append(lines, fmt.Sprintf("    shortest panic: seed %d steps %d torn crashes taken %d: %s", bestPanicSeed, bestPanic.step, bestPanic.torn, bestPanic.panicked))
					if os.Getenv("DISCIPLINE_TRACE") != "" {
						for _, l := range bestPanic.trace {
							if !strings.Contains(l, "applies") {
								lines = append(lines, "      "+l)
							}
						}
					}
				}
				if best != nil {
					lines = append(lines, fmt.Sprintf("    shortest split: seed %d steps %d (preVote=%v checkQuorum=%v unsyncedCC=%v pTorn=%v maxTorn=%d bgCrash=%v term1=%v; torn crashes taken %d): %s",
						bestSeed, best.step, bestP.preVote, bestP.checkQuorum, bestP.unsyncedCC, bestP.pTorn, bestP.maxTorn, bestP.bgCrash, bestP.term1, best.torn, best.detail))
					if os.Getenv("DISCIPLINE_TRACE") != "" {
						for _, l := range best.trace {
							if !strings.Contains(l, "applies") || strings.Contains(l, "SPLIT") {
								lines = append(lines, "      "+l)
							}
						}
					}
				}
			}
			t.Log("\n" + strings.Join(lines, "\n"))
		})
	}
}

// ---------------------------------------------------------------------------
// The tier-2 panic, deterministic. A node's first Ready at the cluster's first
// term carries the term change 0 -> 1 and entry 1@1. Torn between the two
// writes (entries first, as the README allows), it restarts at term 0 with
// entry 1@1: a log term above its term. Rejecting a MsgPreVote from a peer
// whose log is behind, it answers with its own term, 0, and raft.send panics.
// No message of the torn Ready was sent.
func TestDisciplineTier2TermZeroPanic(t *testing.T) {
	for _, torn := range []bool{false, true} {
		t.Run(fmt.Sprintf("torn=%v", torn), func(t *testing.T) {
			cfg := func(id uint64, s *MemoryStorage) *Config {
				c := newTestConfig(id, 10, 1, s)
				c.PreVote = true
				return c
			}
			type member struct {
				rn *RawNode
				s  *MemoryStorage
				d  *disk
			}
			ms := map[uint64]*member{}
			for id := uint64(1); id <= 3; id++ {
				s := newTestMemoryStorage(withPeers(1, 2, 3))
				rn, err := NewRawNode(cfg(id, s))
				if err != nil {
					t.Fatal(err)
				}
				ms[id] = &member{rn: rn, s: s, d: &disk{hs: &pb.HardState{}}}
			}
			var net []*pb.Message
			// process one Ready of node id; tornAt: crash it between the writes
			ready := func(id uint64, tornAt bool) {
				m := ms[id]
				rd := m.rn.Ready()
				m.d.appendEnts(rd.Entries)
				if tornAt {
					s := newTestMemoryStorage(withPeers(1, 2, 3))
					_ = s.Append(m.d.ents)
					_ = s.SetHardState(m.d.hs)
					rn, err := NewRawNode(cfg(id, s))
					if err != nil {
						t.Fatal(err)
					}
					t.Logf("node %d torn at Ready hs=%s entries %d..%d; restarted at term %d with last entry %d@%d",
						id, DescribeHardState(rd.HardState), firstIdx(rd.Entries), lastIdx(rd.Entries),
						rn.raft.Term, rn.raft.raftLog.lastEntryID().index, rn.raft.raftLog.lastEntryID().term)
					m.rn, m.s = rn, s
					return
				}
				if !IsEmptyHardState(rd.HardState) {
					m.d.hs = rd.HardState
					_ = m.s.SetHardState(rd.HardState)
				}
				_ = m.s.Append(rd.Entries)
				net = append(net, rd.Messages...)
				m.rn.Advance(rd)
			}
			// deliver the queued messages that pass keep, drop the rest
			deliver := func(keep func(*pb.Message) bool) {
				msgs := net
				net = nil
				for _, m := range msgs {
					if keep(m) {
						_ = ms[m.GetTo()].rn.Step(m)
					}
				}
			}
			all := func(*pb.Message) bool { return true }
			// 1. Node 1 wins term 1 with node 2's votes; node 3 hears nothing.
			_ = ms[1].rn.Campaign()
			ready(1, false) // MsgPreVote to 2, 3
			deliver(func(m *pb.Message) bool { return m.GetTo() == 2 })
			ready(2, false)
			deliver(all)
			ready(1, false) // term 1, MsgVote
			deliver(func(m *pb.Message) bool { return m.GetTo() == 2 })
			ready(2, false)
			deliver(all)
			ready(1, false) // leader: entry 1@1, MsgApp to 2 and 3
			if ms[1].rn.raft.state != StateLeader {
				t.Fatalf("node 1 is %v", ms[1].rn.raft.state)
			}
			// 2. Only node 3 gets the MsgApp: its Ready raises the term 0 -> 1
			// and carries entry 1@1.
			deliver(func(m *pb.Message) bool { return m.GetTo() == 3 })
			if !ms[3].rn.HasReady() {
				t.Fatal("node 3 has no Ready")
			}
			ready(3, torn)
			net = nil
			// 3. Node 2 (term 1, empty log) pre-campaigns; node 3 must reject
			// (its log is ahead).
			_ = ms[2].rn.Campaign()
			ready(2, false)
			var panicked any
			func() {
				defer func() { panicked = recover() }()
				deliver(func(m *pb.Message) bool { return m.GetTo() == 3 })
			}()
			if panicked != nil {
				t.Errorf("node 3 panicked: %v", panicked)
			} else {
				t.Logf("no panic; node 3 term %d", ms[3].rn.raft.Term)
			}
		})
	}
}

// A tier-2 Ready that changes only the vote, deterministic: node 3, a deposed
// leader stepped down to term 2 with no vote and no leader, grants node 5's
// MsgVote at term 2 and, before its Ready, appends the term-2 leader's entry
// 2@2 (node 1's probe matches its log). Torn: entry 2@2 kept, the vote for 5
// lost (never sent). Then the cluster runs on: no index may be committed twice.
func TestDisciplineTier2VoteOnly(t *testing.T) {
	seeds := envInt("DISCIPLINE_SEEDS", 300)
	for _, torn := range []bool{false, true} {
		t.Run(fmt.Sprintf("torn=%v", torn), func(t *testing.T) {
			total := 0
			for seed := 0; seed < seeds; seed++ {
				total += tier2VoteOnly(t, torn, int64(seed), seed == 0)
			}
			t.Logf("%d seeds, %d committed indexes checked (summed over seeds)", seeds, total)
		})
	}
}

func tier2VoteOnly(t *testing.T, torn bool, seed int64, verbose bool) int {
	{
		{
			cfg := func(id uint64, s *MemoryStorage) *Config {
				c := newTestConfig(id, 10, 1, s)
				c.CheckQuorum = true // a lower-term heartbeat gets an answer
				return c
			}
			type member struct {
				rn *RawNode
				s  *MemoryStorage
				d  *disk
			}
			peers := []uint64{1, 2, 3, 4, 5}
			ms := map[uint64]*member{}
			for _, id := range peers {
				s := newTestMemoryStorage(withPeers(peers...))
				rn, err := NewRawNode(cfg(id, s))
				if err != nil {
					t.Fatal(err)
				}
				ms[id] = &member{rn: rn, s: s, d: &disk{hs: &pb.HardState{}}}
			}
			applied := map[uint64]string{}
			var net []*pb.Message
			var tornHS *pb.HardState
			ready := func(id uint64, tornAt bool) {
				m := ms[id]
				rd := m.rn.Ready()
				m.d.appendEnts(rd.Entries)
				if tornAt {
					tornHS = rd.HardState
					s := newTestMemoryStorage(withPeers(peers...))
					_ = s.Append(m.d.ents)
					_ = s.SetHardState(m.d.hs)
					rn, err := NewRawNode(cfg(id, s))
					if err != nil {
						t.Fatal(err)
					}
					m.rn, m.s = rn, s
					return
				}
				if !IsEmptyHardState(rd.HardState) {
					m.d.hs = rd.HardState
					_ = m.s.SetHardState(rd.HardState)
				}
				_ = m.s.Append(rd.Entries)
				net = append(net, rd.Messages...)
				for _, e := range rd.CommittedEntries {
					if p, ok := applied[e.GetIndex()]; ok && p != entrySig(e) {
						t.Errorf("SPLIT at index %d: %s vs %s (node %d)", e.GetIndex(), p, entrySig(e), id)
					}
					applied[e.GetIndex()] = entrySig(e)
				}
				m.rn.Advance(rd)
			}
			deliver := func(keep func(*pb.Message) bool) {
				msgs := net
				net = nil
				for _, m := range msgs {
					if keep(m) {
						_ = ms[m.GetTo()].rn.Step(m)
					}
				}
			}
			readyAll := func(except uint64) {
				for _, id := range peers {
					if id != except && ms[id].rn.HasReady() {
						ready(id, false)
					}
				}
			}
			stabilize := func(keep func(*pb.Message) bool, except uint64) {
				for i := 0; i < 50; i++ {
					readyAll(except)
					deliver(keep)
				}
			}
			all := func(*pb.Message) bool { return true }
			// Node 3 leads term 1, everyone has 1@1.
			_ = ms[3].rn.Campaign()
			stabilize(all, 0)
			if ms[3].rn.raft.state != StateLeader {
				t.Fatalf("node 3 is %v", ms[3].rn.raft.state)
			}
			// Node 1 wins term 2 with {1,2,4}; nodes 3 and 5 hear nothing.
			// (Node 3 hands over with MsgTimeoutNow, which overrides the lease.)
			in := map[uint64]bool{1: true, 2: true, 4: true}
			ms[3].rn.TransferLeader(1)
			readyAll(0)
			deliver(func(m *pb.Message) bool { return m.GetFrom() == 3 && m.GetTo() == 1 && m.GetType() == pb.MsgTimeoutNow })
			var held []*pb.Message // node 1's first MsgApp to node 3, delivered later
			stabilize(func(m *pb.Message) bool {
				if m.GetFrom() == 1 && m.GetTo() == 3 && m.GetType() == pb.MsgApp && len(held) == 0 {
					held = append(held, m)
				}
				return in[m.GetFrom()] && in[m.GetTo()]
			}, 0)
			if ms[1].rn.raft.state != StateLeader || ms[1].rn.raft.Term != 2 {
				t.Fatalf("node 1 is %v at term %d", ms[1].rn.raft.state, ms[1].rn.raft.Term)
			}
			net = nil
			// Node 3's heartbeat reaches node 4, whose answer (term 2) deposes it.
			for i := 0; i < 2; i++ {
				ms[3].rn.Tick()
			}
			readyAll(0)
			deliver(func(m *pb.Message) bool { return m.GetFrom() == 3 && m.GetTo() == 4 })
			readyAll(0)
			deliver(func(m *pb.Message) bool { return m.GetFrom() == 4 && m.GetTo() == 3 })
			readyAll(0)
			net = nil
			r3 := ms[3].rn.raft
			if r3.Term != 2 || r3.Vote != 0 || r3.lead != 0 {
				t.Fatalf("node 3: term %d vote %d lead %d", r3.Term, r3.Vote, r3.lead)
			}
			// Node 5 campaigns at term 2; node 3 grants. Then node 1's first
			// MsgApp (prev 1@1, entry 2@2) reaches node 3. Both before node 3's
			// Ready.
			_ = ms[5].rn.Campaign()
			readyAll(3)
			deliver(func(m *pb.Message) bool { return m.GetFrom() == 5 && m.GetTo() == 3 })
			if len(held) != 1 {
				t.Fatalf("held %d", len(held))
			}
			_ = ms[3].rn.Step(held[0])
			rd := ms[3].rn.readyWithoutAccept()
			if verbose {
				t.Logf("node 3's Ready: hs=%s entries %d..%d (durable: %s)", DescribeHardState(rd.HardState),
					firstIdx(rd.Entries), lastIdx(rd.Entries), DescribeHardState(ms[3].d.hs))
			}
			if len(rd.Entries) == 0 || rd.HardState.GetVote() != 5 || rd.HardState.GetTerm() != ms[3].d.hs.GetTerm() {
				t.Fatalf("not a vote-only tier-2 Ready")
			}
			ready(3, torn)
			if torn && verbose {
				t.Logf("node 3 torn: kept entries to %d, lost vote %d; restarted term %d vote %d",
					lastIdx(ms[3].d.ents), tornHS.GetVote(), ms[3].rn.raft.Term, ms[3].rn.raft.Vote)
			}
			// Everything heals; then random elections and proposals.
			rng := rand.New(rand.NewSource(seed))
			for round := 0; round < 200; round++ {
				switch rng.Intn(4) {
				case 0:
					_ = ms[peers[rng.Intn(5)]].rn.Campaign()
				case 1:
					_ = ms[peers[rng.Intn(5)]].rn.Propose([]byte(fmt.Sprintf("p%d", round)))
				default:
					ms[peers[rng.Intn(5)]].rn.Tick()
				}
				stabilize(func(m *pb.Message) bool { return rng.Intn(4) != 0 }, 0)
			}
			return len(applied)
		}
	}
}
