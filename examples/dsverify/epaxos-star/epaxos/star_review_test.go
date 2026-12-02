package epaxos

import "testing"

// TestH104WaitingThreshold (n = 5, f = 2, e = 2: fast quorum 3, |Q| = 3, n - f - e = 1): the
// optimized protocol may abort a recovery on Waiting(id', k') only if k' > n - f - e (Fig. 5
// l. 74, Lemma 12); the baseline's rule (abort on any Waiting) is unsafe here, since Lemma 9
// needs n >= 2e + f + 1. id = 0.0 (PUT k1 by p0) takes the fast path with p1, p2; id' = 3.0 (PUT
// k1 by p3, not knowing id) is pre-accepted by p4 only; p4 recovers id' with Q' = {4, 0, 1}
// (|R'| = 1 = |Q'| - e, I' = {id}, id's coordinator p0 in Q': no Lemma 11 abort) and sends
// Waiting(id', 1). p2 then recovers id with Q = {2, 1, 3}: I = {id'}, |R| = 2: it must wait (k' =
// 1 is not > 1), not abort with a Nop (id was committed with its payload by p0).
func TestH104WaitingThreshold(t *testing.T) {
	c := newClusterQ(t, 5, 2, 3)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.propose(3, put(1, "b"))
	c.run(kind("PreAccept"), from(3), to(4))
	c.drop(kind("PreAccept"), from(3))
	c.drop(kind("PreAcceptReply"), to(3))

	// p4 recovers id' = 3.0 with Q' = {4, 0, 1}
	c.recoverWith(4, 3, 0, 0, 1)
	c.validate(3, 0, 4, 0, 1)
	if n := c.count(kind("Waiting"), from(4)); n == 0 {
		t.Fatalf("p4 sent no Waiting for 3.0 (inst %s)", instString(c.inst(4, 3, 0)))
	}
	if c.inst(4, 3, 0).waitingK != 1 {
		t.Fatalf("Waiting k = %d, want 1", c.inst(4, 3, 0).waitingK)
	}

	// p0 takes the fast path for id = 0.0
	c.run(kind("PreAcceptReply"), to(0), instOf(0, 0))
	c.mustCommit(0, 0, 0, false)
	c.drop(kind("Commit"), from(0))

	// p2 receives Waiting(3.0, 1), then recovers 0.0 with Q = {2, 1, 3}
	c.run(kind("Waiting"), from(4), to(2))
	c.recoverWith(2, 0, 0, 1, 3)
	c.validate(0, 0, 2, 1, 3)
	c.settle(not(fromAny(0)), not(toAny(0)), not(kind("Waiting")))
	c.checkInvariants()
	if in := c.inst(2, 0, 0); committed(in) || (in.Status == ACCEPTED && isNop(in.Cmds)) {
		t.Fatalf("p2 decided 0.0 as %s although p0 committed it on the fast path", instString(in))
	}
	// heal: everything delivered, every replica recovers what it has not committed
	if !c.heal(20, everyone(5)...) {
		t.Fatalf("not healed")
	}
	c.checkInvariants()
	c.mustCommit(2, 0, 0, false)
}

// TestReviewRecoverySeqInR (n = 5, f = 2, e = 2: fast quorum 3, |Q| = 3): R (Fig. 5 l. 57) is the
// replies pre-accepted with their initial value, and in SwiftPaxos the value is (seq, deps): a
// reply whose deps equal initDep but whose seq does not is not in R. y = 4.0 ([PUT k1, PUT k2] by
// p4) is pre-accepted by p0, p1, p2 with seq s; p1 knew w = 3.0 (PUT k2 by p3), so p4 takes the
// slow path and only p1 accepts y, with seq s + 1. id = 0.0 (PUT k1 by p0, initial (s + 1,
// {4.0})) takes the fast path with p2, p3 (whose votes equal it); p1's vote has the same deps and
// seq s + 2 (its largest seq of k1 is y's accepted one). p1 then recovers id with Q = {1, 2, 4}:
// R = {p2}, |R| = 1 = |Q| - e, Validate (s + 1, {4.0}), which agrees with p0's commit. A recovery
// that ignores seq in R (review mutant MG) puts p1 first in R and commits seq s + 2.
func TestReviewRecoverySeqInR(t *testing.T) {
	c := newClusterQ(t, 5, 2, 3)
	c.propose(3, put(2, "w"))
	c.run(kind("PreAccept"), from(3), to(1))
	c.drop(instOf(3, 0))
	c.propose(4, put(1, "y"), put(2, "y"))
	c.run(kind("PreAccept"), from(4), toAny(0, 1, 2))
	c.drop(kind("PreAccept"), from(4))
	c.run(kind("PreAcceptReply"), toAny(4), fromAny(1, 2))
	c.run(kind("Accept"), from(4), to(1))
	c.drop(instOf(4, 0))
	if y0, y1 := c.inst(0, 4, 0), c.inst(1, 4, 0); y1.Status != ACCEPTED || y1.Seq <= y0.Seq {
		t.Fatalf("4.0 at p0 %s, at p1 %s: want p1 accepted with a higher seq", instString(y0), instString(y1))
	}

	c.propose(0, put(1, "c"))
	in0 := c.inst(0, 0, 0)
	c.run(kind("PreAccept"), from(0), toAny(1, 2, 3))
	c.drop(kind("PreAccept"), from(0))
	if in1 := c.inst(1, 0, 0); !sameDeps(in1.Deps, in0.initDeps) || in1.Seq == in0.initSeq {
		t.Fatalf("p1's vote %s, want initial deps %v with a seq other than %d", instString(in1), in0.initDeps, in0.initSeq)
	}
	c.run(kind("PreAcceptReply"), from(2), to(0))
	c.run(kind("PreAcceptReply"), from(3), to(0))
	c.mustCommit(0, 0, 0, false)
	c.drop(fromAny(0))
	c.drop(toAny(0))

	c.recoverWith(1, 0, 0, 2, 4)
	c.validate(0, 0, 1, 2, 4)
	c.settle(not(fromAny(0)), not(toAny(0)))
	c.checkInvariants()
	c.mustCommit(1, 0, 0, false)
	if a, b := c.inst(1, 0, 0), c.inst(0, 0, 0); a.Seq != b.Seq || !sameDeps(a.Deps, b.Deps) {
		t.Fatalf("p1 recovered 0.0 as %s, p0 committed %s", instString(a), instString(b))
	}
}
