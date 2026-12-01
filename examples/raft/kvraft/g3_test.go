package kvraft

import (
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"testing"

	"github.com/mit-pdos/etcd-grove/examples/lib/durable"
	"go.etcd.io/raft/v3"
	pb "go.etcd.io/raft/v3/raftpb"
)

// The G3, G4 and G5 points of the sequential driver (#66 T3; notes/kvraft-noatomic-hist-design.md,
// sections 1 and 6), tested in Go: a Ready whose first entry, or whose snapshot, the durable image
// already holds (G3), a crash in such a Ready that leaves an acknowledgement of the lag state's own
// term above the cut log (G4), and a held snapshot in a term-changing Ready (G5).
//
// The interleaving of the design note (node N holds (o, t_s); leader t_u's MsgApp conflicts at o in
// N's memory; leader t_n > t_u's MsgApp restores (o, t_s) before N's Ready) is not reached by raft's
// own messages with this driver: t_n's leader starts with Next = its last index + 1 (raft.go's
// reset), and its log holds (o, t_s), so its first MsgApp to N has a prev index of at least o, which
// N rejects (N's memory has t_u's entry at o, or nothing there); Next goes down only on N's answer
// at t_n (MaybeDecrTo, BecomeProbe and BecomeSnapshot follow N's responses; a compaction is never
// above the stored snapshot, so a MsgSnap's index is above Next-1), and N answers only after the
// Ready holding t_u's entry is written whole, so the restore comes after D0 lost (o, t_s).
// TestContractG3Natural checks this. The other tests deliver the restoring message early: a MsgApp
// (or MsgSnap) built from the t_n leader's own log, as the leader sends it once Next is lowered, so
// its contents are a message raft sends in that term; only its timing is forged.

// durImage is a member's durable state: its file as start opens it (openStorage), or the empty
// storage's image if it has none.
func durImage(m *member) *image {
	data, ok := durable.Read(m.r.file)
	if !ok {
		return newStorage(m.boot).img
	}
	s, good := openStorage(m.boot, []byte(data))
	if !good {
		m.t.Fatal("a file this package did not write")
	}
	return s.img
}

func imgLast(m *image) uint64 { return m.prev + uint64(len(m.ents)) }

// imgTerm is the term of the image's log at i (its start's at prev), if it has one.
func imgTerm(m *image, i uint64) (uint64, bool) {
	if i == m.prev {
		return m.prevTerm, true
	}
	if i > m.prev && i <= imgLast(m) {
		return m.ents[i-m.prev-1].GetTerm(), true
	}
	return 0, false
}

// gPoint is a Ready against the durable state d0 it is written over: j its leading entries d0 holds
// (same index and term), snapHeld whether d0 holds its snapshot's (index, term), termChange whether
// it raises the term.
type gPoint struct {
	d0         *image
	j          int
	snapHeld   bool
	termChange bool
}

func classify(d0 *image, rd *raft.Ready) gPoint {
	g := gPoint{d0: d0}
	if !raft.IsEmptySnap(rd.Snapshot) {
		md := rd.Snapshot.GetMetadata()
		if tm, ok := imgTerm(d0, md.GetIndex()); ok && md.GetIndex() > 0 && tm == md.GetTerm() {
			g.snapHeld = true
		}
	}
	for _, e := range rd.Entries {
		tm, ok := imgTerm(d0, e.GetIndex())
		if !ok || e.GetIndex() <= d0.prev || tm != e.GetTerm() {
			break
		}
		g.j++
	}
	g.termChange = !raft.IsEmptyHardState(rd.HardState) && rd.HardState.GetTerm() > d0.hs.GetTerm()
	return g
}

func (g gPoint) g3() bool { return g.j >= 1 || g.snapHeld }

// g4 is whether the crash after k of the writes imgs of a G3 Ready leaves a state at d0's term
// whose log ends below an entry of d0 of d0's term (an acknowledgement of the lag state's own term
// above the cut log).
func (g gPoint) g4(boot *pb.ConfState, imgs [][]byte, k int) bool {
	if !g.g3() || k < 1 || k >= len(imgs) {
		return false
	}
	c, good := openStorage(boot, imgs[k-1])
	if !good {
		panic("a crash state does not open")
	}
	t0 := g.d0.hs.GetTerm()
	if c.img.hs.GetTerm() != t0 {
		return false
	}
	for i := imgLast(c.img) + 1; i <= imgLast(g.d0); i++ {
		if tm, ok := imgTerm(g.d0, i); ok && tm == t0 {
			return true
		}
	}
	return false
}

// gCounts counts the Readys of a run: G3 ones (of which term-changing, with held entries, with a
// held snapshot, and crashed inside: a crash before, between or after its writes), the crashes that
// left a G4 state, and the G5 Readys (and those crashed after a write).
type gCounts struct {
	readys, crashes, g3, g3T, g3Ents, g3Snap, g3Crash, g4, g5, g5Crash int
}

func (a *gCounts) add(b gCounts) {
	a.readys += b.readys
	a.crashes += b.crashes
	a.g3 += b.g3
	a.g3T += b.g3T
	a.g3Ents += b.g3Ents
	a.g3Snap += b.g3Snap
	a.g3Crash += b.g3Crash
	a.g4 += b.g4
	a.g5 += b.g5
	a.g5Crash += b.g5Crash
}

func (a gCounts) String() string {
	return fmt.Sprintf("%d Readys, %d crashes; G3 %d (term-changing %d, held entries %d, held snapshot %d, crashed %d); G4 %d; G5 %d (crashed after a write %d)",
		a.readys, a.crashes, a.g3, a.g3T, a.g3Ents, a.g3Snap, a.g3Crash, a.g4, a.g5, a.g5Crash)
}

// action is what a policy does with a message: deliver it, drop it, or keep it in the network.
type action int

const (
	deliverIt action = iota
	dropIt
	holdIt
)

// cluster is members driven by hand (contract_test.go's member), with a network of messages,
// Readys classified (gPoint) and crashed by crash (nil: none; a result outside 0..len(imgs): no
// crash), every crash state of a G3 Ready restarted at every Config.Applied (restartAll) if
// restarts, and the members in held taking no Ready.
type cluster struct {
	t        *testing.T
	boot     *pb.ConfState
	ids      []uint64
	ms       map[uint64]*member
	net      []*pb.Message
	applied  map[uint64]uint64
	crash    func(id uint64, g gPoint, rd *raft.Ready, imgs [][]byte) int
	restarts bool
	held     map[uint64]bool
	gc       gCounts
	// onReady, if set, sees every classified Ready
	onReady func(id uint64, g gPoint, rd *raft.Ready)
}

func newCluster(t *testing.T, n uint64) *cluster {
	c := &cluster{t: t, ms: map[uint64]*member{}, applied: map[uint64]uint64{}, held: map[uint64]bool{}, restarts: true}
	var voters []uint64
	for id := uint64(1); id <= n; id++ {
		voters = append(voters, id)
	}
	c.boot = &pb.ConfState{Voters: voters}
	dir := t.TempDir()
	for _, id := range voters {
		c.ids = append(c.ids, id)
		m := newMember(t, dir, id, c.boot)
		m.applied = c.applied
		c.ms[id] = m
	}
	return c
}

// readyOf handles one Ready of member id.
func (c *cluster) readyOf(id uint64) {
	m := c.ms[id]
	hook := func(rd *raft.Ready, imgs [][]byte) int {
		g := classify(durImage(m), rd)
		if c.onReady != nil {
			c.onReady(id, g, rd)
		}
		c.gc.readys++
		k := -1
		if c.crash != nil {
			k = c.crash(id, g, rd, imgs)
		}
		crashed := k >= 0 && k <= len(imgs)
		if crashed {
			c.gc.crashes++
		}
		if g.g3() {
			c.gc.g3++
			if g.termChange {
				c.gc.g3T++
			}
			if g.j >= 1 {
				c.gc.g3Ents++
			}
			if g.snapHeld {
				c.gc.g3Snap++
			}
			if crashed {
				c.gc.g3Crash++
			}
			if c.restarts {
				if data, ok := durable.Read(m.r.file); ok {
					restartAll(c.t, id, c.boot, []byte(data))
				}
				for _, b := range imgs {
					restartAll(c.t, id, c.boot, b)
				}
			}
		}
		if crashed && g.g4(c.boot, imgs, k) {
			c.gc.g4++
		}
		if g.snapHeld && g.termChange {
			c.gc.g5++
			if crashed && k >= 1 {
				c.gc.g5Crash++
			}
		}
		return k
	}
	msgs, _ := m.ready(hook)
	c.net = append(c.net, msgs...)
}

// readys handles every Ready of the members not held.
func (c *cluster) readys() {
	for _, id := range c.ids {
		if c.held[id] {
			continue
		}
		for c.ms[id].rn.HasReady() {
			c.readyOf(id)
		}
	}
}

// step delivers msg to its recipient; a MsgSnap delivered is reported to its sender as finished,
// as the transport does (transport.go).
func (c *cluster) step(msg *pb.Message) {
	c.ms[msg.GetTo()].rn.Step(msg)
	if msg.GetType() == pb.MessageType_MsgSnap {
		c.ms[msg.GetFrom()].rn.ReportSnapshot(msg.GetTo(), raft.SnapshotFinish)
	}
}

// lose drops msg: a MsgSnap lost is reported to its sender as failed.
func (c *cluster) lose(msg *pb.Message) {
	if msg.GetType() == pb.MessageType_MsgSnap {
		c.ms[msg.GetFrom()].rn.ReportSnapshot(msg.GetTo(), raft.SnapshotFailure)
	}
}

// deliver passes over the network once by policy; it reports whether it delivered anything.
func (c *cluster) deliver(policy func(*pb.Message) action) bool {
	msgs := c.net
	c.net = nil
	any := false
	for _, msg := range msgs {
		switch policy(msg) {
		case deliverIt:
			c.step(msg)
			any = true
		case dropIt:
			c.lose(msg)
		default:
			c.net = append(c.net, msg)
		}
	}
	return any
}

// settle handles Readys and delivers by policy until nothing is delivered.
func (c *cluster) settle(policy func(*pb.Message) action) {
	for i := 0; i < 1000; i++ {
		c.readys()
		if !c.deliver(policy) {
			break
		}
	}
	c.readys()
}

// take removes the messages of the network that match and returns them.
func (c *cluster) take(match func(*pb.Message) bool) []*pb.Message {
	var out, keep []*pb.Message
	for _, msg := range c.net {
		if match(msg) {
			out = append(out, msg)
		} else {
			keep = append(keep, msg)
		}
	}
	c.net = keep
	return out
}

func (c *cluster) last(id uint64) uint64 {
	l, _ := c.ms[id].r.storage.LastIndex()
	return l
}

func (c *cluster) leader() uint64 {
	for _, id := range c.ids {
		if c.ms[id].rn.Status().RaftState == raft.StateLeader {
			return id
		}
	}
	return 0
}

// forgeApp is the MsgApp leader l sends to `to` when its Next for `to` is prev+1: the entries of its
// stored log after prev (at most max), at its term, with its commit index; nil if l's log does not
// reach prev.
func (c *cluster) forgeApp(l, to, prev uint64, max int) *pb.Message {
	m := c.ms[l]
	s := m.r.storage
	lt, err := s.Term(prev)
	if err != nil {
		return nil
	}
	last := c.last(l)
	hi := last + 1
	if hi > prev+1+uint64(max) {
		hi = prev + 1 + uint64(max)
	}
	var es []*pb.Entry
	if prev+1 < hi {
		es, err = s.Entries(prev+1, hi, 1<<30)
		if err != nil {
			return nil
		}
	}
	st := m.rn.Status()
	return &pb.Message{Type: pb.MessageType_MsgApp.Enum(), From: new(l), To: new(to), Term: new(st.HardState.GetTerm()),
		Index: new(prev), LogTerm: new(lt), Entries: es, Commit: new(st.HardState.GetCommit())}
}

// forgeSnap is the MsgSnap leader l sends to `to` with its stored snapshot (nil if it has none).
func (c *cluster) forgeSnap(l, to uint64) *pb.Message {
	m := c.ms[l]
	sn, err := m.r.storage.MemoryStorage.Snapshot()
	if err != nil || raft.IsEmptySnap(sn) {
		return nil
	}
	return &pb.Message{Type: pb.MessageType_MsgSnap.Enum(), From: new(l), To: new(to),
		Term: new(m.rn.Status().HardState.GetTerm()), Snapshot: sn}
}

// converge heals the network and ticks every member until all have applied the same index (after
// a last proposal through the leader); it fails the test if they do not.
func (c *cluster) converge() {
	saved, savedR := c.crash, c.restarts
	c.crash = nil
	c.restarts = false
	all := func(*pb.Message) action { return deliverIt }
	for round := 0; round < 400; round++ {
		for _, id := range c.ids {
			c.ms[id].rn.Tick()
		}
		c.settle(all)
		if round%20 == 19 {
			if l := c.leader(); l != 0 {
				c.ms[l].rn.Propose([]byte("conv" + strconv.Itoa(round)))
				c.settle(all)
			}
		}
		if round >= 40 {
			ai := c.ms[c.ids[0]].ai
			same := ai > 0
			for _, id := range c.ids {
				if c.ms[id].ai != ai {
					same = false
				}
			}
			if same && c.leader() != 0 {
				c.crash, c.restarts = saved, savedR
				return
			}
		}
	}
	var s string
	for _, id := range c.ids {
		st := c.ms[id].rn.Status()
		first, _ := c.ms[id].r.storage.FirstIndex()
		s += fmt.Sprintf(" %d:%d(%v term %d commit %d log %d..%d snap %d)", id, c.ms[id].ai, st.RaftState,
			st.HardState.GetTerm(), st.HardState.GetCommit(), first, c.last(id), c.ms[id].r.storage.snapIndex())
	}
	if l := c.leader(); l != 0 {
		for id, pr := range c.ms[l].rn.Status().Progress {
			s += fmt.Sprintf("; progress %d: %v", id, pr)
		}
	}
	c.t.Fatalf("the replicas do not converge: applied%s", s)
}

func isVote(msg *pb.Message) bool {
	switch msg.GetType() {
	case pb.MessageType_MsgPreVote, pb.MessageType_MsgPreVoteResp, pb.MessageType_MsgVote, pb.MessageType_MsgVoteResp:
		return true
	}
	return false
}

func between(msg *pb.Message, a uint64, bs ...uint64) bool {
	for _, b := range bs {
		if (msg.GetFrom() == a && msg.GetTo() == b) || (msg.GetFrom() == b && msg.GetTo() == a) {
			return true
		}
	}
	return false
}

// roles are the five members of the G3 interleaving: a leads t_s and t_n, u leads t_u, n is N,
// v1 and v2 vote for u and then for a.
type roles struct{ a, u, n, v1, v2 uint64 }

// g3Build builds the design note's interleaving from a cluster where a leads (and every member's
// log is the leader's), with x entries (x >= 1): (2) only N gets a's next x entries, o..o+x-1
// (N's durable D0, acknowledged at t_s, never committed); (3) u wins t_u > t_s with v1's and v2's
// votes (logs ending at o-1) and appends (o, t_u); N steps its MsgApp (the conflict at o, in memory
// only: N's Readys are held from here); (4) a, which learned t_u from u's vote request, wins
// t_n = t_u+1 with v1's and v2's votes and commits o..o+x with them, (o+x, t_n) its empty entry;
// its messages to N are kept in the network. It returns o and the three terms, or an error if a
// step did not go as planned. No Ready is crashed meanwhile.
func g3Build(c *cluster, r roles, x int) (o, ts, tu, tn uint64, err error) {
	saved := c.crash
	c.crash = nil
	defer func() { c.crash = saved }()
	c.net = nil
	ts = c.ms[r.a].rn.Status().HardState.GetTerm()
	o = c.last(r.a) + 1
	// (2) only a <-> N
	onlyAN := func(msg *pb.Message) action {
		if between(msg, r.a, r.n) {
			return deliverIt
		}
		return dropIt
	}
	for i := 0; i < x; i++ {
		c.ms[r.a].rn.Propose([]byte("x" + strconv.Itoa(i)))
		c.settle(onlyAN)
	}
	// heartbeats, for a probe or a snapshot a's storage did not have at hand (Storage.Snapshot)
	for i := 0; i < 5; i++ {
		c.ms[r.a].rn.Tick()
		c.settle(onlyAN)
	}
	d0 := durImage(c.ms[r.n])
	for i := o; i < o+uint64(x); i++ {
		if tm, ok := imgTerm(d0, i); !ok || tm != ts {
			return 0, 0, 0, 0, fmt.Errorf("N does not hold (%d, %d) durably", i, ts)
		}
	}
	if c.ms[r.a].rn.Status().HardState.GetCommit() >= o {
		return 0, 0, 0, 0, fmt.Errorf("o committed at t_s")
	}
	// (3) u wins t_u with v1 and v2; its MsgApp to N is kept, the others dropped
	p3 := func(msg *pb.Message) action {
		if msg.GetFrom() == r.u && msg.GetTo() == r.n && msg.GetType() == pb.MessageType_MsgApp {
			return holdIt
		}
		if between(msg, r.u, r.v1, r.v2) && isVote(msg) {
			return deliverIt
		}
		// a learns t_u from u's vote request (and rejects it: its log is ahead)
		if between(msg, r.u, r.a) && (msg.GetType() == pb.MessageType_MsgVote || msg.GetType() == pb.MessageType_MsgVoteResp) {
			return deliverIt
		}
		return dropIt
	}
	for try := 0; try < 3 && c.ms[r.u].rn.Status().RaftState != raft.StateLeader; try++ {
		c.ms[r.u].rn.Campaign()
		c.settle(p3)
	}
	if st := c.ms[r.u].rn.Status(); st.RaftState != raft.StateLeader {
		return 0, 0, 0, 0, fmt.Errorf("u is %v at term %d; v1, v2 at %d, %d", st.RaftState, st.HardState.GetTerm(),
			c.ms[r.v1].rn.Status().HardState.GetTerm(), c.ms[r.v2].rn.Status().HardState.GetTerm())
	}
	tu = c.ms[r.u].rn.Status().HardState.GetTerm()
	apps := c.take(func(msg *pb.Message) bool { return msg.GetFrom() == r.u && msg.GetTo() == r.n })
	if len(apps) == 0 || tu <= ts {
		return 0, 0, 0, 0, fmt.Errorf("no MsgApp from u at t_u %d", tu)
	}
	c.held[r.n] = true
	for _, msg := range apps {
		c.step(msg)
	}
	if !c.ms[r.n].rn.HasReady() || c.ms[r.n].rn.Status().HardState.GetTerm() != tu {
		return 0, 0, 0, 0, fmt.Errorf("N did not take t_u's MsgApp")
	}
	c.net = nil
	if st := c.ms[r.a].rn.Status(); st.HardState.GetTerm() != tu || st.RaftState != raft.StateFollower {
		return 0, 0, 0, 0, fmt.Errorf("a did not learn t_u")
	}
	// (4) a wins t_n with v1 and v2; its messages to N are kept, u's dropped
	p5 := func(msg *pb.Message) action {
		if msg.GetTo() == r.n || msg.GetFrom() == r.n {
			if msg.GetFrom() == r.a {
				return holdIt
			}
			return dropIt
		}
		if msg.GetFrom() == r.u || msg.GetTo() == r.u {
			return dropIt
		}
		return deliverIt
	}
	c.ms[r.a].rn.Campaign()
	c.settle(p5)
	st := c.ms[r.a].rn.Status()
	tn = st.HardState.GetTerm()
	if st.RaftState != raft.StateLeader || tn <= tu || st.HardState.GetCommit() < o+uint64(x) || c.last(r.a) != o+uint64(x) {
		return 0, 0, 0, 0, fmt.Errorf("a: %v at term %d, commit %d, last %d", st.RaftState, tn, st.HardState.GetCommit(), c.last(r.a))
	}
	return o, ts, tu, tn, nil
}

// g3Setup is g3Build on a new cluster of five, with a = 1, u = 2, N = 5, v1, v2 = 3, 4 and x = 3,
// after member 1 has won term 1 and committed two entries everywhere.
func g3Setup(t *testing.T) (c *cluster, o, ts, tu, tn uint64) {
	c = newCluster(t, 5)
	all := func(*pb.Message) action { return deliverIt }
	c.ms[1].rn.Campaign()
	c.settle(all)
	for i := 0; i < 2; i++ {
		c.ms[1].rn.Propose([]byte("a" + strconv.Itoa(i)))
		c.settle(all)
	}
	if c.leader() != 1 {
		t.Fatal("member 1 does not lead")
	}
	o, ts, tu, tn, err := g3Build(c, roles{1, 2, 5, 3, 4}, 3)
	if err != nil {
		t.Fatal(err)
	}
	return c, o, ts, tu, tn
}

// TestContractG3Natural: from g3Setup, member 1's own messages reach N: its first MsgApp's prev
// index is at least o, N rejects it in the Ready that also writes t_u's entry at o, and the Ready
// that restores (o, t_s) comes after it: no Ready of the run is a G3 Ready, and the cluster
// converges.
func TestContractG3Natural(t *testing.T) {
	c, o, _, tu, _ := g3Setup(t)
	for _, msg := range c.net {
		if msg.GetFrom() == 1 && msg.GetTo() == 5 && msg.GetType() == pb.MessageType_MsgApp && msg.GetIndex() < o {
			t.Fatalf("member 1 sent N a MsgApp at prev %d < o = %d", msg.GetIndex(), o)
		}
	}
	firstN := true
	c.onReady = func(id uint64, g gPoint, rd *raft.Ready) {
		if id != 5 || !firstN {
			return
		}
		firstN = false
		if len(rd.Entries) == 0 || rd.Entries[0].GetIndex() != o || rd.Entries[0].GetTerm() != tu || g.j != 0 {
			t.Fatalf("N's first Ready: %d entries, the first %v, %d held", len(rd.Entries), rd.Entries, g.j)
		}
	}
	delete(c.held, 5)
	c.settle(func(*pb.Message) action { return deliverIt })
	c.converge()
	if firstN || c.gc.g3 != 0 {
		t.Fatalf("N had no Ready, or a G3 Ready was reached: %s", c.gc)
	}
	t.Logf("%s", c.gc)
}

// g3Restore delivers to N, early, a's restoring message (snap false: the MsgApp at prev o-1 with
// o..o+x; snap true: a MsgSnap of a's snapshot, taken at o+1, a t_s entry N holds, and its log
// compacted there), and handles N's Ready (a T Ready of t_n whose first x entries, or whose
// snapshot, D0 holds), crashed after k of its writes (k past them: no crash). It returns the
// classified Ready and its number of writes, or an error if the Ready is not the one planned.
func g3Restore(c *cluster, r roles, o, ts uint64, x int, snap bool, k int) (gPoint, int, error) {
	c.take(func(msg *pb.Message) bool { return msg.GetTo() == r.n || msg.GetFrom() == r.n })
	var msg *pb.Message
	if snap {
		l := c.ms[r.a]
		l.r.dmu.Lock()
		err := l.r.storage.CreateSnapshot(o+1, c.boot, encodeApp(c.applied[o+1], o+1))
		if err == nil {
			err = l.r.storage.Compact(o + 1)
		}
		l.r.dmu.Unlock()
		if err != nil {
			return gPoint{}, 0, err
		}
		l.r.persist()
		msg = c.forgeSnap(r.a, r.n)
	} else {
		msg = c.forgeApp(r.a, r.n, o-1, 100)
	}
	if msg == nil {
		return gPoint{}, 0, fmt.Errorf("no message to forge")
	}
	c.step(msg)
	var got gPoint
	writes := -1
	saved := c.crash
	c.crash = func(id uint64, g gPoint, rd *raft.Ready, imgs [][]byte) int {
		got, writes = g, len(imgs)
		return k
	}
	c.readyOf(r.n)
	c.crash = saved
	delete(c.held, r.n)
	if writes < 0 {
		return got, 0, fmt.Errorf("N had no Ready")
	}
	if snap {
		if !got.snapHeld || !got.termChange {
			return got, writes, fmt.Errorf("N's Ready is not G5: %+v", got)
		}
	} else if got.j != x || !got.termChange {
		return got, writes, fmt.Errorf("N's Ready holds %d leading entries (want %d), term change %v", got.j, x, got.termChange)
	}
	if got.d0.hs.GetTerm() != ts {
		return got, writes, fmt.Errorf("D0 at term %d, want t_s %d", got.d0.hs.GetTerm(), ts)
	}
	return got, writes, nil
}

// g3Crashed is one run of the forged G3 scenario (g3Setup, g3Restore), continued: the network heals
// and the cluster runs with random proposals, ticks, losses, snapshots and crashes, and must
// converge, the replicas agreeing at every index. It returns the classified Ready, its number of
// writes, and the counts.
func g3Crashed(t *testing.T, snap bool, k int, seed int64) (gPoint, int, gCounts) {
	c, o, ts, _, _ := g3Setup(t)
	got, writes, err := g3Restore(c, roles{1, 2, 5, 3, 4}, o, ts, 3, snap, k)
	if err != nil {
		t.Fatal(err)
	}
	rnd := rand.New(rand.NewSource(seed))
	c.crash = func(_ uint64, _ gPoint, _ *raft.Ready, imgs [][]byte) int {
		if rnd.Intn(6) == 0 {
			return rnd.Intn(len(imgs) + 1)
		}
		return -1
	}
	randomRun(c, rnd, 1500, false)
	c.converge()
	return got, writes, c.gc
}

// randomRun runs steps random steps of the cluster: ticks, proposals, snapshots, deliveries with
// loss and a changing partition, Readys (crashed by c.crash), and, if forge, early restoring
// messages from the leader of the highest term (restore, below).
func randomRun(c *cluster, rnd *rand.Rand, steps int, forge bool) {
	n := len(c.ids)
	cut := map[uint64]bool{}
	// holder is whether member j's stored log has term t0 at o
	holder := func(j, o, t0 uint64) bool {
		tm, err := c.ms[j].r.storage.Term(o)
		return err == nil && tm == t0
	}
	// topLeader is the leader of the highest term above t, other than id, whose log has t0 at o
	// (any log if o is 0); 0 if none
	topLeader := func(id, t, o, t0 uint64) uint64 {
		l, lt := uint64(0), t
		for _, j := range c.ids {
			st := c.ms[j].rn.Status()
			if j != id && st.RaftState == raft.StateLeader && st.HardState.GetTerm() > lt && (o == 0 || holder(j, o, t0)) {
				l, lt = j, st.HardState.GetTerm()
			}
		}
		return l
	}
	// restore sends m, early, leader l's MsgApp from m's commit index (or l's log start), where
	// their logs agree, or one time in four l's MsgSnap
	restore := func(l uint64, m *member) {
		var msg *pb.Message
		if rnd.Intn(4) == 0 {
			msg = c.forgeSnap(l, m.id)
		} else {
			first, _ := c.ms[l].r.storage.FirstIndex()
			prev := m.rn.Status().HardState.GetCommit()
			if prev < first-1 {
				prev = first - 1
			}
			if last := c.last(l); prev > last {
				prev = last
			}
			msg = c.forgeApp(l, m.id, prev, 1+rnd.Intn(8))
		}
		if msg != nil {
			c.step(msg)
		}
	}
	// pending: the members that stepped a MsgApp (of term pend.t) conflicting at pend.o with their
	// durable log (whose term there is pend.t0), t_u's in G3's terms; their Readys are held (for at
	// most 2000 steps) until a restoring message reaches them from a leader of a higher term whose
	// log has the durable entry at pend.o (t_n's); meanwhile a member whose log has it campaigns
	// now and then
	type pend struct {
		since    int
		t, o, t0 uint64
	}
	pending := map[uint64]pend{}
	for i := 0; i < steps; i++ {
		for id, p := range pending {
			if i-p.since > 2000 {
				delete(pending, id)
			} else if l := topLeader(id, p.t, p.o, p.t0); l != 0 && rnd.Intn(4) == 0 {
				restore(l, c.ms[id])
				delete(pending, id)
			} else if rnd.Intn(50) == 0 {
				j := uint64(1 + rnd.Intn(n))
				if j != id && holder(j, p.o, p.t0) {
					c.ms[j].rn.Campaign()
				}
			}
		}
		if i%120 == 0 {
			cut = map[uint64]bool{}
			for j := 0; j < rnd.Intn(n/2+1); j++ {
				cut[uint64(1+rnd.Intn(n))] = true
			}
		}
		m := c.ms[uint64(1+rnd.Intn(n))]
		switch k := rnd.Intn(16); {
		case k < 4:
			m.rn.Tick()
		case k < 6:
			m.rn.Propose([]byte("p" + strconv.Itoa(i)))
		case k < 7:
			m.snap()
		case k < 12:
			if len(c.net) == 0 {
				continue
			}
			j := rnd.Intn(len(c.net))
			msg := c.net[j]
			c.net = append(c.net[:j], c.net[j+1:]...)
			if rnd.Intn(10) == 0 || cut[msg.GetTo()] != cut[msg.GetFrom()] {
				c.lose(msg)
				continue
			}
			to := c.ms[msg.GetTo()]
			// a MsgApp that conflicts with the recipient's durable log
			var conflict *pend
			if _, ok := pending[to.id]; forge && !ok && msg.GetType() == pb.MessageType_MsgApp {
				d0 := durImage(to)
				for _, e := range msg.GetEntries() {
					if tm, ok := imgTerm(d0, e.GetIndex()); ok && e.GetIndex() > d0.prev && tm != e.GetTerm() {
						conflict = &pend{since: i, t: msg.GetTerm(), o: e.GetIndex(), t0: tm}
						break
					}
				}
			}
			c.step(msg)
			if conflict != nil && rnd.Intn(2) == 0 {
				pending[to.id] = *conflict
			}
		case k < 14:
			if _, ok := pending[m.id]; !ok && m.rn.HasReady() {
				c.readyOf(m.id)
			}
		default:
			if !forge {
				continue
			}
			if l := topLeader(m.id, 0, 0, 0); l != 0 && cut[l] == cut[m.id] {
				restore(l, m)
			}
		}
	}
}

// TestContractG3Entries: the forged G3 interleaving with entries (row 10 of the design note's table:
// a T Ready of t_n whose first three entries D0 holds), crashed after each of its writes (and not
// at all), each run continued to convergence; a crash after the first or second entry image leaves
// N at t_s with (o+2, t_s) dropped (G4).
func TestContractG3Entries(t *testing.T) {
	var total gCounts
	g4 := 0
	for k := 0; k <= 6; k++ {
		for rep := 0; rep < 3; rep++ {
			_, writes, gc := g3Crashed(t, false, k, int64(100*k+rep))
			if writes != 5 {
				t.Fatalf("N's Ready made %d writes, want 5 (four entries, the hard state)", writes)
			}
			if (k == 1 || k == 2) && gc.g4 == 0 {
				t.Fatalf("crash after %d: no G4 state", k)
			}
			g4 += gc.g4
			total.add(gc)
		}
	}
	t.Logf("%s", total)
	if g4 == 0 {
		t.Fatal("no G4 state")
	}
}

// TestContractG3Snapshot: the forged G3 interleaving with a snapshot (row 11: G5, a T Ready of t_n
// whose snapshot at o+1, a t_s entry, D0 holds), crashed after each of its writes (the snapshot
// image, which drops (o+2, t_s): G4; the hard state) and not at all, continued to convergence.
func TestContractG3Snapshot(t *testing.T) {
	var total gCounts
	for k := 0; k <= 3; k++ {
		for rep := 0; rep < 3; rep++ {
			_, writes, gc := g3Crashed(t, true, k, int64(1000+100*k+rep))
			if writes != 2 {
				t.Fatalf("N's Ready made %d writes, want 2 (the snapshot, the hard state)", writes)
			}
			if k == 1 && gc.g4 == 0 {
				t.Fatal("crash after the snapshot image: no G4 state")
			}
			total.add(gc)
		}
	}
	t.Logf("%s", total)
	if total.g5 == 0 || total.g5Crash == 0 {
		t.Fatalf("no G5: %s", total)
	}
}

// TestContractG3Random runs five replicas with random ticks, proposals, snapshots, losses,
// partitions and crashes at every prefix of a Ready's writes (one in 10, one in 2 in a G3 Ready),
// over many seeds (KVRAFT_G3_SEEDS, default 64; 8 with -short), twice per seed:
//   - with raft's own messages only (randomRun without forging), where no G3 Ready is expected;
//   - with early restoring messages: randomRun's forging (a leader's MsgApp from the recipient's
//     commit index or its MsgSnap, and, after a MsgApp conflicting with the recipient's durable log,
//     the recipient's Readys held until a leader of a higher term holding the durable entry exists),
//     and three times per run the whole G3 interleaving built from the random state reached (after
//     the cluster converges: random roles, 1 to 4 entries, the entries or the snapshot form, N's
//     Ready crashed after a random number of its writes or not at all), each crash state of a G3
//     Ready also restarted at every Config.Applied.
//
// It counts the G3/G4/G5 Readys and crashes; each run must converge, the replicas agreeing at
// every index (the state machine's hash chain), and nothing may panic.
func TestContractG3Random(t *testing.T) {
	seeds := 64
	if testing.Short() {
		seeds = 8
	}
	if s, err := strconv.Atoi(os.Getenv("KVRAFT_G3_SEEDS")); err == nil && s > 0 {
		seeds = s
	}
	var forged, natural gCounts
	built, skipped := 0, 0
	for seed := int64(1); seed <= int64(seeds); seed++ {
		for _, forge := range []bool{false, true} {
			c := newCluster(t, 5)
			c.restarts = forge
			rnd := rand.New(rand.NewSource(seed))
			c.crash = func(_ uint64, g gPoint, _ *raft.Ready, imgs [][]byte) int {
				if rnd.Intn(10) == 0 || (g.g3() && rnd.Intn(2) == 0) {
					return rnd.Intn(len(imgs) + 1)
				}
				return -1
			}
			func() {
				defer func() {
					if p := recover(); p != nil {
						t.Fatalf("seed %d (forge %v): panic: %v", seed, forge, p)
					}
				}()
				for round := 0; round < 4; round++ {
					randomRun(c, rnd, 1500, forge)
					if !forge || round == 3 {
						continue
					}
					c.converge()
					perm := rnd.Perm(5)
					r := roles{uint64(perm[0] + 1), uint64(perm[1] + 1), uint64(perm[2] + 1), uint64(perm[3] + 1), uint64(perm[4] + 1)}
					// a campaigns (no crash meanwhile)
					c.net = nil
					saved := c.crash
					c.crash = nil
					c.ms[r.a].rn.Campaign()
					c.settle(func(*pb.Message) action { return deliverIt })
					c.crash = saved
					if st := c.ms[r.a].rn.Status(); st.RaftState != raft.StateLeader {
						skipped++
						if testing.Verbose() {
							var s string
							for _, id := range c.ids {
								li, _ := c.ms[id].r.storage.LastIndex()
								lt, _ := c.ms[id].r.storage.Term(li)
								s += fmt.Sprintf(" %d:%v/t%d/last(%d,%d)", id, c.ms[id].rn.Status().RaftState, c.ms[id].rn.Status().HardState.GetTerm(), li, lt)
							}
							t.Logf("seed %d round %d: %d did not win:%s", seed, round, r.a, s)
						}
						continue
					}
					x := 1 + rnd.Intn(4)
					snap := x >= 2 && rnd.Intn(3) == 0
					o, ts, _, _, err := g3Build(c, r, x)
					if err == nil {
						writes := x + 2
						if snap {
							writes = 2
						}
						_, _, err = g3Restore(c, r, o, ts, x, snap, rnd.Intn(writes+2))
					}
					delete(c.held, r.n)
					if err != nil {
						skipped++
						if testing.Verbose() {
							t.Logf("seed %d round %d: G3 not built: %v", seed, round, err)
						}
						continue
					}
					built++
				}
				c.converge()
			}()
			if forge {
				forged.add(c.gc)
			} else {
				natural.add(c.gc)
			}
		}
	}
	t.Logf("%d seeds, raft's own messages: %s", seeds, natural)
	t.Logf("%d seeds, with early restoring messages (%d G3 interleavings built, %d not): %s", seeds, built, skipped, forged)
	if natural.g3 != 0 {
		t.Logf("raft's own messages reached %d G3 Readys", natural.g3)
	}
	if forged.g3 == 0 || forged.g3Crash == 0 || forged.g4 == 0 || forged.g5 == 0 {
		t.Fatalf("G3, G4 or G5 not reached: %s", forged)
	}
}
