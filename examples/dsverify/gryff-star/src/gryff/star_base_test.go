package gryff

// Gryff's base under EPaxos*'s recovery at N = 5 (notes/epaxos-optimized-quorum-plan.md §9.3): the
// two runs (i) and (ii), which a recovery from Q = {p2, p4, p5} cannot tell apart. Replicas p1..p5
// are 0..4; one key, initial carstamp t0 (zero); r = CAS(0 -> 2) at replica 0.
//
//  (i)  a write w' is under way: its second phase reached 3 and 4 (t1), not a majority; r's
//       PreAccept reaches 1 and 2, whose stores are at t0: both reply equal;
//  (ii) a write w completed before r was invoked, at 2, 3, 4 (t1, a majority); r's PreAccept
//       reaches 1 (equal) and 2 (base t1: unequal).
//
// Then 0 and 2 crash, and 1 recovers r with 3 and 4. At e = 2 (fast quorum 3 of 5, EPaxos*'s
// optimum) the leader commits r on the fast path in (i), so the recovery must decide r with base
// t0; it does, in both runs, which in (ii) executes r's CAS on a base older than w, completed
// before r was invoked (linearizability broken). At e = 1 (fast quorum 4 of 5, what
// configureQuorums takes at N = 5) there is no fast commit in (i), and the recovery decides a
// no-op in both runs.

import (
	"testing"

	"gryff/src/epaxosproto"
	"gryff/src/gryffproto"
	"gryff/src/state"
)

// baseRun runs (i) (completed false) or (ii) (completed true) at fast-quorum failures e, and
// returns the cluster.
func baseRun(t *testing.T, e int, completed bool) *tcluster {
	c := newCluster(t, 5)
	for i := 0; i < 5; i++ {
		c.e[i].fastE = e
	}
	t1 := gryffproto.Tag{Ts: 1, Cid: 50}
	ws := []int32{3, 4}
	if completed {
		ws = []int32{2, 3, 4}
	}
	for _, i := range ws {
		i := i
		c.onReplica(i, "HandleOverwrite", func() { c.e[i].R.HandleOverwrite(state.Key(1), state.Value(1001), &t1) })
	}
	c.propose(0, cas(1, 0, 2))
	c.settle(kind("PreAccept"), toAny(1, 2))
	c.settle(kind("PreAcceptReply"), to(0))
	// 0 and 2 crash (crash-stop); what they sent is lost
	c.dead[0], c.dead[2] = true, true
	c.drop(fromAny(0, 2))
	c.recover(1, 0, 0)
	c.settle()
	return c
}

// TestStarFiveReplicasBaseE2: at e = 2 (set by hand: configureQuorums never takes it at N = 5), the
// recovery decides the same in both runs, (i)'s fast commit, which in (ii) breaks
// linearizability. This is why N = 5 takes e = 1.
func TestStarFiveReplicasBaseE2(t *testing.T) {
	t1 := gryffproto.Tag{Ts: 1, Cid: 50}
	ri := baseRun(t, 2, false)
	if in := ri.inst(0, 0, 0); !committed(in) {
		t.Fatalf("(i): the leader did not commit on the fast path at e = 2:\n%s", ri.summary())
	}
	fast := *ri.inst(0, 0, 0)
	rec := ri.inst(1, 0, 0)
	if !committed(rec) || !sameCmds(rec.Cmds, fast.Cmds) || rec.Base != fast.Base || rec.Seq != fast.Seq || rec.Deps != fast.Deps {
		t.Fatalf("(i): the recovery did not decide the fast commit %s:\n%s", instString(&fast), ri.summary())
	}
	ri.check()

	rii := baseRun(t, 2, true)
	rec2 := rii.inst(1, 0, 0)
	if !committed(rec2) {
		t.Fatalf("(ii): the recovery did not decide:\n%s", rii.summary())
	}
	// indistinguishable: the same decision
	if !sameCmds(rec2.Cmds, rec.Cmds) || rec2.Base != rec.Base {
		t.Fatalf("(ii) decided %s, (i) %s: the runs were told apart", instString(rec2), instString(rec))
	}
	// and in (ii) it breaks (B): r is decided with a base older than w's carstamp t1, though w
	// completed at a majority before r was invoked
	if !(len(rec2.Cmds) > 0 && t1.GreaterThan(rec2.Base.T)) {
		t.Fatalf("(ii): expected the stale base t0 at e = 2, got %s", instString(rec2))
	}
	rii.check()
	// the CAS executes on (0, t0) and succeeds; its result's carstamp is below t1, so the replicas
	// that hold w (3, 4) keep w's value: the client would be told the CAS succeeded, and reads
	// return w's value
	for _, i := range []int32{1, 3, 4} {
		rii.execute(i)
	}
	rii.settle()
	for _, i := range []int32{1, 3, 4} {
		if v := rii.e[i].R.GetCurrentValue(state.Key(1)); i != 1 && v != 1001 {
			t.Fatalf("(ii): replica %d stores %d, want w's 1001", i, v)
		}
		if len(rii.execs[i]) != 1 || rii.execs[i][0].v != 2 || !t1.GreaterThan(rii.execs[i][0].t) {
			t.Fatalf("(ii): replica %d executed %v, want r's successful CAS (2)", i, rii.execs[i])
		}
	}
}

// TestStarFiveReplicasBaseE1: at e = 1, the configured fast quorum at N = 5, run (i) has no fast
// commit, and the recovery decides a no-op in both runs (r's client resubmits it).
func TestStarFiveReplicasBaseE1(t *testing.T) {
	for _, completed := range []bool{false, true} {
		c := baseRun(t, 1, completed)
		if c.e[0].fastE != 1 {
			t.Fatalf("e = %d", c.e[0].fastE)
		}
		if in := c.inst(0, 0, 0); in.Status == epaxosproto.COMMITTED {
			t.Fatalf("completed %v: the leader committed with 3 of 5 at e = 1:\n%s", completed, c.summary())
		}
		rec := c.inst(1, 0, 0)
		if !committed(rec) || !isNop(rec.Cmds) {
			t.Fatalf("completed %v: the recovery decided %s, want a no-op:\n%s", completed, instString(rec), c.summary())
		}
		c.check()
	}
}

// TestStarFiveReplicasBaseDefault: configureQuorums takes e = 1 at N = 5.
func TestStarFiveReplicasBaseDefault(t *testing.T) {
	c := newCluster(t, 5)
	if c.e[0].fastE != 1 || c.e[0].fastPathQuorum() != 4 {
		t.Fatalf("N = 5: e = %d, fast quorum %d", c.e[0].fastE, c.e[0].fastPathQuorum())
	}
}

// TestStarRecoveryRaisedBase (N = 4, e = 1; review h132's obligation 1: a pre-acceptor records
// the base it raised, so that l. 57's dep = initDep compares it): a write w completed at 1, 2, 3
// (t1) before r = CAS(0 -> 2) was invoked at 0 (store t0). r's PreAccept reaches 1 and 2, which
// raise the base to t1 (unequal replies: no fast path); 0 crashes; 1 recovers r with 2 and 3. The
// copies at 1 and 2 hold base t1, not initDep's t0, so R is empty and the recovery decides a no-op;
// a copy that recorded the leader's t0 would be in R, and r would be decided with the stale base.
func TestStarRecoveryRaisedBase(t *testing.T) {
	c := newCluster(t, 4)
	t1 := gryffproto.Tag{Ts: 1, Cid: 50}
	for _, i := range []int32{1, 2, 3} {
		i := i
		c.onReplica(i, "HandleOverwrite", func() { c.e[i].R.HandleOverwrite(state.Key(1), state.Value(1001), &t1) })
	}
	c.propose(0, cas(1, 0, 2))
	c.settle(kind("PreAccept"), toAny(1, 2))
	c.dead[0] = true
	c.drop(from(0))
	c.recover(1, 0, 0)
	c.settle()
	rec := c.inst(1, 0, 0)
	if !committed(rec) {
		t.Fatalf("the recovery did not decide:\n%s", c.summary())
	}
	if len(rec.Cmds) > 0 && t1.GreaterThan(rec.Base.T) {
		t.Fatalf("r decided with base %v, older than w's %v, which completed before r's invocation:\n%s", rec.Base, t1, c.summary())
	}
	c.check()
}

// TestStarRecoveryBaseInR (N = 4, e = 1; review h132's obligation 2, the fast rule and l. 57 the
// same variant: both compare the base): a write w' is under way at 3 only (t1). r = CAS(0 -> 2) at
// 0 is pre-accepted by 1, 2 (equal) and 3 (base raised to t1); 1's and 2's replies reach 0, which
// commits on the fast path with base t0 and crashes. 3 recovers r with 1 and 2: its own copy has
// the initial seq and deps but not the initial base, so it is not in R, and the recovery validates
// 1's copy and decides 0's fast commit. An l. 57 that ignored the base would take 3's copy (the
// first reply in Q) and decide base t1.
func TestStarRecoveryBaseInR(t *testing.T) {
	c := newCluster(t, 4)
	t1 := gryffproto.Tag{Ts: 1, Cid: 50}
	c.onReplica(3, "HandleOverwrite", func() { c.e[3].R.HandleOverwrite(state.Key(1), state.Value(1001), &t1) })
	c.propose(0, cas(1, 0, 2))
	c.settle(kind("PreAccept"), toAny(1, 2, 3))
	c.settle(kind("PreAcceptReply"), fromAny(1, 2), to(0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("no fast commit at 0:\n%s", c.summary())
	}
	c.dead[0] = true
	c.drop(from(0))
	c.drop(to(0))
	c.recover(3, 0, 0)
	c.settle()
	if !committed(c.inst(3, 0, 0)) {
		t.Fatalf("the recovery did not decide:\n%s", c.summary())
	}
	c.check()
}
