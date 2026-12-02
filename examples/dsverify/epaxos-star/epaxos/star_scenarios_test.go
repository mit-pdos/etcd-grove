package epaxos

// EPaxos*'s recovery on the schedules the paper uses (Ryabinin, Gotsman, Sutra, "Making Democracy
// Work: Fixing and Simplifying Egalitarian Paxos", OPODIS'25, arXiv 2511.02743v3), each scheduled
// message by message on the in-memory cluster (cluster_test.go). Replica pK is the paper's
// p(K+1) where the paper numbers processes from 1. "Line N" is a line of the paper's Fig. 5.

import (
	"testing"
)

// newClusterQ builds n replicas with f failures and the requested fast quorum size (0: the
// default, the largest valid e), not thrifty (the paper's protocol: PreAccept and Accept to all).
func newClusterQ(t *testing.T, n, f, fastQuorum int) *tcluster {
	c := newCluster(t, n)
	for _, r := range c.r {
		r.configureQuorums(f, fastQuorum)
		r.Thrifty = false
	}
	return c
}

// recoverWith has replica i recover q.k with the recovery quorum qs (i first, then qs in order):
// its Prepares reach qs only, and their RecoverOKs reach i in that order. The messages that
// follow (Validate, Accept, ...) stay pending.
func (c *tcluster) recoverWith(i, q, k int32, qs ...int32) {
	c.recover(i, q, k)
	for _, a := range qs {
		c.run(kind("Prepare"), from(i), to(a), instOf(q, k))
	}
	c.drop(kind("Prepare"), from(i), instOf(q, k))
	for _, a := range qs {
		c.run(kind("PrepareReply"), from(a), to(i), instOf(q, k))
	}
}

// validate delivers the recovery of q.k's Validates and the ValidateOKs among the replicas rs.
func (c *tcluster) validate(q, k int32, rs ...int32) {
	c.run(kind("Validate"), instOf(q, k), among(rs...))
	c.run(kind("ValidateOK"), instOf(q, k), among(rs...))
}

func (c *tcluster) checkInvariants() {
	c.t.Helper()
	if e := c.agreementError(); e != "" {
		c.t.Fatal(e)
	}
	if e := c.depsError(); e != "" {
		c.t.Fatal(e)
	}
}

func (c *tcluster) mustCommit(i, q, k int32, nop bool) {
	c.t.Helper()
	in := c.inst(i, q, k)
	if !committed(in) {
		c.t.Fatalf("replica %d did not commit %d.%d: %s", i, q, k, in2s(in))
	}
	if isNop(in.Cmds) != nop {
		c.t.Fatalf("replica %d committed %d.%d with Nop = %v, want %v: %s", i, q, k, isNop(in.Cmds), nop, in2s(in))
	}
}

func in2s(in *Instance) string {
	if in == nil {
		return "<nil>"
	}
	return instString(in)
}

// figure4 runs Fig. 4's schedule up to id” (n = 5, f = 2, the given fast quorum): c = 0.0 by p1
// (PUT k1) commits on the fast path with p2, p3, p4 (deps empty); c' = 4.0 by p5 (PUT k1)
// pre-accepted by p3, p4 with {id}, committed on the slow path with deps {id}, which p2 never
// learns; c” = 0.1 by p1 (PUT k1) with initial deps {id} (p1 does not know id'), pre-accepted by
// p2 with them. p1 is then disconnected and p4, p5 fail.
func figure4(t *testing.T, fastQuorum int) *tcluster {
	c := newClusterQ(t, 5, 2, fastQuorum)
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2, 3))
	c.drop(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), to(0))
	c.mustCommit(0, 0, 0, false)
	c.run(kind("Commit"), from(0), toAny(1, 2, 3))
	c.drop(kind("Commit"), from(0))

	c.r[4].Alive[0], c.r[4].Alive[1] = false, false // p5 reaches p3 and p4 only
	c.propose(4, put(1, "c'"))
	c.run(kind("PreAccept"), from(4), toAny(2, 3))
	c.drop(kind("PreAccept"), from(4))
	c.run(kind("PreAcceptReply"), to(4))
	c.run(kind("Accept"), from(4), toAny(2, 3))
	c.drop(kind("Accept"), from(4))
	c.run(kind("AcceptReply"), to(4))
	c.mustCommit(4, 4, 0, false)
	if !inDeps(c.inst(4, 4, 0).Deps, 0, 0) {
		t.Fatalf("setup: id' does not depend on id: %s", instString(c.inst(4, 4, 0)))
	}
	c.run(kind("Commit"), from(4), toAny(2, 3))
	c.drop(kind("Commit"), from(4))

	c.propose(0, put(1, "c''"))
	if !inDeps(c.inst(0, 0, 1).initDeps, 0, 0) || inDeps(c.inst(0, 0, 1).initDeps, 4, 0) {
		t.Fatalf("setup: id'' initial deps are not {id}: %v", c.inst(0, 0, 1).initDeps)
	}
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(kind("PreAccept"), from(0))
	c.drop(kind("PreAcceptReply"))
	if c.inst(1, 0, 1).Status != PREACCEPTED_EQ {
		t.Fatalf("setup: p2 did not pre-accept id'' with its initial deps: %s", in2s(c.inst(1, 0, 1)))
	}
	return c
}

// TestStarFigure4: Fig. 4 and Example 6 as the paper draws them (n = 5, f = 2, e = 1): p2
// recovers id” with Q = {p2, p1, p3}. The naive Fast-Paxos-like recovery would see p1 and p2
// pre-accepting id” with its initial deps {id} (|R| = 2 >= |Q| - e) and recover id” without
// id', breaking Invariant 2 (Visibility) with id'. EPaxos*: the initial coordinator p1 is in Q, so
// id” did not take the fast path: Accept(Nop) (line 14).
func TestStarFigure4(t *testing.T) {
	c := figure4(t, 4)
	c.recoverWith(1, 0, 1, 0, 2)
	if c.count(kind("Validate")) != 0 {
		t.Fatalf("p2 validated instead of line 14")
	}
	c.settle(instOf(0, 1), among(0, 1, 2))
	c.mustCommit(1, 0, 1, true)
	c.checkInvariants()
}

// TestStarExample6Validation: Example 6 with the optimized fast quorum (e = 2, fast quorum 3)
// and the initial coordinator outside the recovery quorum: p1 has crashed, p2 recovers id” with
// Q = {p2, p3, p5}. |R| = 1 = |Q| - e: the naive recovery would recover id” with {id}. Validate
// (line 18): p3 and p5 committed id' (PUT k1, conflicting) with deps {id}, without id”: id'
// invalidates id” (Definition 7), so the recovery aborts with a Nop (line 24). id” could not
// take the fast path: every fast quorum holds p3, p4 or p5, which knew id' first.
func TestStarExample6Validation(t *testing.T) {
	c := figure4(t, 3)
	c.r[4].handleCommit(&Commit{4, 4, 0, c.inst(4, 4, 0).bal, c.inst(4, 4, 0).Cmds, c.inst(4, 4, 0).Seq, copyDeps(c.inst(4, 4, 0).Deps)})
	c.recoverWith(1, 0, 1, 2, 4)
	lb := c.inst(1, 0, 1).lb
	if !lb.validating || lb.rmax != 1 {
		t.Fatalf("p2 did not validate with |R_max| = 1: validating %v rmax %d", lb.validating, lb.rmax)
	}
	c.validate(0, 1, 1, 2, 4)
	if lb.validating || len(lb.invReplica) == 0 {
		t.Fatalf("no invalidating instance reported")
	}
	c.settle(instOf(0, 1), among(1, 2, 4))
	c.mustCommit(1, 0, 1, true)
	c.checkInvariants()
}

// TestStarValidationRecoversFastPath: c = 0.0 (PUT k1) takes the fast path with p2 and p3 (3 of
// 5); only p1 learns it is committed, then p1 crashes. p4 recovers 0.0 with Q = {p4, p2, p5}:
// |R| = 1 = |Q| - e, Validate, nothing invalidates it (I = {}, line 22): 0.0 is recovered with its
// fast-path value. p1's commit and the recovered one agree (Invariant 1).
func TestStarValidationRecoversFastPath(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), to(0))
	c.mustCommit(0, 0, 0, false)
	c.drop(kind("Commit"))

	c.recoverWith(3, 0, 0, 1, 4)
	c.validate(0, 0, 3, 1, 4)
	if l := c.inst(3, 0, 0).lb; len(l.invReplica) != 0 || c.inst(3, 0, 0).Status != ACCEPTED {
		t.Fatalf("p4 did not accept after an empty I: %s", in2s(c.inst(3, 0, 0)))
	}
	c.settle(instOf(0, 0), among(1, 3, 4))
	c.mustCommit(3, 0, 0, false)
	c.checkInvariants()
}

// TestStarLemma11: c = 0.0 (PUT k1) by p1, pre-accepted by p2 only; c' = 4.0 (PUT k1) by p5,
// pre-accepted by p3 and p4 only; p1 and p5 crash. p2 recovers 0.0 with Q = {p2, p3, p4}:
// |R_max| = 1 = |Q| - e, and p3, p4 report 4.0 (not committed, initial deps without 0.0) whose
// initial coordinator p5 is not in Q: Nop (line 23's second disjunct, Lemma 11). Then p3 recovers
// 4.0 with {p3, p4, p2}: |R| = 2 > |Q| - e, I = {0.0} (committed as a Nop: not invalidating,
// line 44), so it is accepted with its value.
func TestStarLemma11(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0))
	c.propose(4, put(1, "c'"))
	c.run(kind("PreAccept"), from(4), toAny(2, 3))
	c.drop(instOf(4, 0))

	c.recoverWith(1, 0, 0, 2, 3)
	c.validate(0, 0, 1, 2, 3)
	lb := c.inst(1, 0, 0).lb
	if lb.waiting || c.inst(1, 0, 0).Status != ACCEPTED || !isNop(c.inst(1, 0, 0).Cmds) {
		t.Fatalf("p2 did not accept a Nop by Lemma 11: %s (I %v)", in2s(c.inst(1, 0, 0)), lb.invReplica)
	}
	c.settle(instOf(0, 0), among(1, 2, 3))
	c.mustCommit(1, 0, 0, true)

	c.recoverWith(2, 4, 0, 3, 1)
	c.settle(instOf(4, 0), among(1, 2, 3))
	c.mustCommit(2, 4, 0, false)
	c.checkInvariants()
}

// waitSetup: c = 0.0 (PUT k1) by p1 pre-accepted by p3 (and p1); c' = 3.0 (PUT k1) by p4,
// pre-accepted by p5. p5 recovers 0.0 with Q = {p5, p4, p3}: |R| = 1 = |Q| - e, Validate; p4 and
// p5 report 3.0 (not committed, initial deps without 0.0), p4 (its coordinator) is in Q: Waiting
// (line 26).
func waitSetup(t *testing.T) *tcluster {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(3, put(1, "c'"))
	c.run(kind("PreAccept"), from(3), to(4))
	c.drop(instOf(3, 0))
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), to(2))
	c.drop(instOf(0, 0))

	c.recoverWith(4, 0, 0, 3, 2)
	c.validate(0, 0, 4, 3, 2)
	if lb := c.inst(4, 0, 0).lb; !lb.waiting {
		t.Fatalf("p5 is not waiting: %s (I %v)", in2s(c.inst(4, 0, 0)), lb.invReplica)
	}
	if c.count(kind("Waiting"), from(4)) != 4 {
		t.Fatalf("p5 did not send Waiting to all")
	}
	c.drop(kind("Waiting"))
	return c
}

// TestStarWaitInvalidatingCommit: from waitSetup, p4's 3.0 then takes the fast path with p5 and
// p2 (neither knows 0.0) and its Commit reaches p5: 3.0 is committed, not a Nop, without 0.0 in
// its deps: it invalidates 0.0, whose recovery accepts a Nop (line 28).
func TestStarWaitInvalidatingCommit(t *testing.T) {
	c := waitSetup(t)
	in := c.inst(3, 3, 0)
	c.r[1].handlePreAccept(&PreAccept{3, 3, 0, 3, in.initCmds, in.initSeq, copyDeps(in.initDeps)})
	c.collect()
	c.r[3].handlePreAcceptReply(&PreAcceptReply{3, 0, 3, 3, c.inst(4, 3, 0).Seq, copyDeps(c.inst(4, 3, 0).Deps), c.r[4].CommittedUpTo, PREACCEPTED_EQ})
	c.run(kind("PreAcceptReply"), from(1), to(3))
	c.mustCommit(3, 3, 0, false)
	c.run(kind("Commit"), from(3), to(4))
	if lb := c.inst(4, 0, 0).lb; lb.waiting || c.inst(4, 0, 0).Status != ACCEPTED || !isNop(c.inst(4, 0, 0).Cmds) {
		t.Fatalf("p5 did not accept a Nop at line 28: %s", in2s(c.inst(4, 0, 0)))
	}
	c.settle()
	c.mustCommit(4, 0, 0, true)
	c.checkInvariants()
}

// TestStarWaitLateRecoverOKFromInitialCoordinator: from waitSetup, the RecoverOK of 0.0's initial
// coordinator p1 (outside Q, never committed 0.0) reaches p5 late: line 34, Accept(Nop) (line 37).
func TestStarWaitLateRecoverOKFromInitialCoordinator(t *testing.T) {
	c := waitSetup(t)
	b := c.inst(4, 0, 0).lb.lastTriedBallot
	c.r[0].handlePrepare(&Prepare{4, 0, 0, b})
	c.run(kind("PrepareReply"), from(0), to(4))
	if c.inst(4, 0, 0).lb.waiting || !isNop(c.inst(4, 0, 0).Cmds) {
		t.Fatalf("p5 did not accept a Nop at line 37: %s", in2s(c.inst(4, 0, 0)))
	}
	c.settle()
	c.mustCommit(4, 0, 0, true)
	c.checkInvariants()
}

// TestStarWaitLateRecoverOKCommitted: as waitSetup, but 0.0 did take the fast path (p1 with p3
// and p2; only p1 learns it). p5's recovery with {p5, p4, p3} waits on 3.0; p1's RecoverOK (outside
// Q, committed) arrives late: line 35, Commit with p1's value.
func TestStarWaitLateRecoverOKCommitted(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(3, put(1, "c'"))
	c.run(kind("PreAccept"), from(3), to(4))
	c.drop(instOf(3, 0))
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"))
	c.run(kind("PreAcceptReply"), to(0))
	c.mustCommit(0, 0, 0, false)
	c.drop(kind("Commit"))

	c.recoverWith(4, 0, 0, 3, 2)
	c.validate(0, 0, 4, 3, 2)
	if !c.inst(4, 0, 0).lb.waiting {
		t.Fatalf("p5 is not waiting")
	}
	c.drop(kind("Waiting"))
	b := c.inst(4, 0, 0).lb.lastTriedBallot
	c.r[0].handlePrepare(&Prepare{4, 0, 0, b})
	c.run(kind("PrepareReply"), from(0), to(4))
	c.mustCommit(4, 0, 0, false)
	c.settle()
	c.checkInvariants()
}

// TestStarWaitingAbort (n = 7, f = 3, e = 2, |Q| = 4, n - f - e = 2): c = 0.0 (PUT k1) by p1
// pre-accepted by p2, p3; c' = 6.0 (PUT k1) by p7 pre-accepted by p4, p5, p6; p1 crashes. p4
// recovers 6.0 with {p4, p5, p6, p2}: |R'| = 3 > |Q| - e, I' = {0.0}: Waiting(6.0, 3) (line 26),
// and waits on 0.0. p2 recovers 0.0 with {p2, p3, p7, p4}: |R| = 2, I = {6.0} whose coordinator
// p7 is in Q: Waiting(0.0, 2); 0.0 and 6.0 wait on each other. p2 has received Waiting(6.0, 3)
// with 3 > n - f - e: 0.0 did not take the fast path (Lemma 12), Nop (line 32). Once 0.0 is
// committed as a Nop, p4's wait ends at line 30: 6.0 is accepted with its value. Without line 32
// both recoveries would wait forever (the paper's Sec. 3.3, item 4; Lemma 13).
func TestStarWaitingAbort(t *testing.T) {
	c := newClusterQ(t, 7, 3, 0)
	if c.r[0].fastFailures() != 2 {
		t.Fatalf("e = %d", c.r[0].fastFailures())
	}
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(instOf(0, 0))
	c.propose(6, put(1, "c'"))
	c.run(kind("PreAccept"), from(6), toAny(3, 4, 5))
	c.drop(instOf(6, 0))

	c.recoverWith(3, 6, 0, 4, 5, 1)
	c.validate(6, 0, 3, 4, 5, 1)
	if lb := c.inst(3, 6, 0).lb; !lb.waiting || lb.rmax != 3 {
		t.Fatalf("p4 is not waiting with |R_max| = 3: %s", in2s(c.inst(3, 6, 0)))
	}
	c.run(kind("Waiting"), from(3), to(1))
	c.drop(kind("Waiting"))

	c.recoverWith(1, 0, 0, 2, 6, 3)
	c.validate(0, 0, 1, 2, 6, 3)
	if c.inst(1, 0, 0).lb.waiting || !isNop(c.inst(1, 0, 0).Cmds) {
		t.Fatalf("p2 did not accept a Nop at line 32: %s", in2s(c.inst(1, 0, 0)))
	}
	c.drop(kind("Waiting"))
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.mustCommit(1, 0, 0, true)
	c.mustCommit(3, 0, 0, true)
	c.mustCommit(3, 6, 0, false) // line 30, then the slow path at p4's ballot
	c.checkInvariants()
}

// TestStarAppendixE: the run of the paper's Appendix E (a liveness bug of EPaxos's recovery, n = 9,
// f = 4, fast quorum f + floor((f+1)/2) = 6, e = 3), scheduled in EPaxos*. p1 sends
// PreAccept(id, {}) to p5..p9; p8, p9 pre-accept it. p8 recovers id with {p8, p9, p2, p3, p4}
// (|R| = 2 = |Q| - e) and its Validate reaches p4 only (where EPaxos's TryPreAccept made p4
// pre-accept). p2 sends PreAccept(id', {}) to p5..p9; p5, p6, p7 pre-accept id' with {}, then
// id with {id'}; p2 commits id' with {id} on the slow path with p3, p4, p8, p9. p1, p2, p3, p9
// fail; p4 recovers id with {p4, p5, p6, p7, p8}. In EPaxos it never makes progress; in EPaxos*
// only p8 pre-accepted id with its initial deps (|R| = 1 < |Q| - e = 2): Nop (line 38), id
// committed, consistent with id' (which depends on it).
func TestStarAppendixE(t *testing.T) {
	c := newClusterQ(t, 9, 4, 6)
	if c.r[0].fastFailures() != 3 {
		t.Fatalf("e = %d", c.r[0].fastFailures())
	}
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), toAny(7, 8))
	held := c.take(kind("PreAccept"), from(0), toAny(4, 5, 6))
	c.drop(instOf(0, 0))

	c.recoverWith(7, 0, 0, 8, 1, 2, 3)
	lb := c.inst(7, 0, 0).lb
	if !lb.validating || lb.rmax != 2 {
		t.Fatalf("p8 did not validate with |R| = 2: %s", in2s(c.inst(7, 0, 0)))
	}
	c.run(kind("Validate"), from(7), to(3))
	c.drop(instOf(0, 0))

	c.r[1].Alive[0] = false // p1 is down
	c.propose(1, put(1, "c'"))
	c.run(kind("PreAccept"), from(1), toAny(4, 5, 6))
	for _, m := range held {
		c.deliver(m)
	}
	c.drop(instOf(0, 0))
	c.run(kind("PreAccept"), from(1), toAny(7, 8, 2, 3))
	c.drop(kind("PreAccept"), from(1))
	c.run(kind("PreAcceptReply"), to(1), fromAny(7, 8, 2, 3))
	if c.inst(1, 1, 0).Status != ACCEPTED {
		t.Fatalf("setup: p2 is not on the slow path for id': %s", in2s(c.inst(1, 1, 0)))
	}
	c.drop(kind("PreAcceptReply"), to(1))
	c.settle(instOf(1, 0), among(1, 2, 3, 7, 8))
	c.mustCommit(1, 1, 0, false)
	if !inDeps(c.inst(1, 1, 0).Deps, 0, 0) {
		t.Fatalf("setup: id' does not depend on id: %s", in2s(c.inst(1, 1, 0)))
	}

	c.recoverWith(3, 0, 0, 4, 5, 6, 7)
	c.settle(instOf(0, 0), among(3, 4, 5, 6, 7))
	c.mustCommit(3, 0, 0, true)
	c.settle(not(fromAny(0, 1, 2, 8)), not(toAny(0, 1, 2, 8)))
	c.checkInvariants()
}

// TestStarTwoBallotVariables: the single-ballot bug of EPaxos ("On the correctness of Egalitarian
// Paxos", IPL 2020; its TLA+ counterexample, arXiv 1906.10917): a vote must keep the ballot it
// was cast at (abal), apart from the ballot the replica has joined (bal). 0.0 (PUT k1) by p1 reaches p2 only. Recovery A:
// p2 at b1 with {p2, p3, p4}: Validate, I = {}, Accept(c) at b1 reaches p3 only. Recovery B: p4
// at b2 > b1 with {p4, p5, p1}: p1 (the initial coordinator) is in Q: Accept(Nop) at b2, accepted
// by p5 and p1: committed at p4 (Commits lost). Recovery C: p3 at b3 with {p3, p2, p5}: p3 and p2
// voted c at abal b1, p5 voted Nop at abal b2; all three joined b3, so with one ballot variable
// all three votes would show b3 and c could be picked against the committed Nop. EPaxos* takes U
// = {p5} (the highest abal, line 11): Nop.
func TestStarTwoBallotVariables(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0))

	c.recoverWith(1, 0, 0, 2, 3)
	c.validate(0, 0, 1, 2, 3)
	if c.inst(1, 0, 0).Status != ACCEPTED || isNop(c.inst(1, 0, 0).Cmds) {
		t.Fatalf("setup: p2 did not accept c at b1: %s", in2s(c.inst(1, 0, 0)))
	}
	c.run(kind("Accept"), from(1), to(2))
	c.drop(instOf(0, 0))
	b1 := c.inst(2, 0, 0).vbal

	c.recoverWith(3, 0, 0, 4, 0)
	b2 := c.inst(3, 0, 0).lb.lastTriedBallot
	c.run(kind("Accept"), from(3), toAny(4, 0))
	c.drop(kind("Accept"))
	c.run(kind("AcceptReply"), to(3))
	c.mustCommit(3, 0, 0, true)
	c.drop(instOf(0, 0))
	if c.inst(4, 0, 0).vbal != b2 || c.inst(2, 0, 0).vbal != b1 || b2 <= b1 {
		t.Fatalf("setup: votes p5 %s, p3 %s", in2s(c.inst(4, 0, 0)), in2s(c.inst(2, 0, 0)))
	}

	for c.inst(2, 0, 0).bal <= b2 {
		c.recover(2, 0, 0) // below p5's promise: lost
		c.drop(kind("Prepare"))
	}
	c.recoverWith(2, 0, 0, 1, 4)
	if c.inst(2, 0, 0).Status != ACCEPTED || !isNop(c.inst(2, 0, 0).Cmds) {
		t.Fatalf("p3 did not take the highest abal's vote (Nop): %s", in2s(c.inst(2, 0, 0)))
	}
	c.settle(instOf(0, 0), among(1, 2, 4))
	c.mustCommit(2, 0, 0, true)
	c.checkInvariants()
}

// TestStarValidateStoresPayload: Validate stores the payload at the recovery quorum (Fig. 5
// lines 41-43), so that "no invalidating command will appear in the future" once I = {} (line
// 22). 0.0 (PUT k1) by p1 reaches p2 only; p1 crashes. p2 recovers 0.0 with Q = {p2, p4, p5}: |R|
// = 1 = |Q| - e, Validate, I = {}, Accept(c, {}) at b, delayed. p4 then proposes 3.0 (PUT k1),
// fast-committed with p5 and p3: p4 and p5 stored c at Validate, so 3.0 depends on 0.0 (else 0.0,
// committed with {}, and 3.0 would not be ordered: Visibility).
func TestStarValidateStoresPayload(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(0, put(1, "c"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0))

	c.recoverWith(1, 0, 0, 3, 4)
	c.validate(0, 0, 1, 3, 4)
	if c.inst(1, 0, 0).Status != ACCEPTED || isNop(c.inst(1, 0, 0).Cmds) {
		t.Fatalf("setup: p2 did not accept c: %s", in2s(c.inst(1, 0, 0)))
	}
	delayed := c.take(instOf(0, 0))

	c.r[3].Alive[0], c.r[3].Alive[1] = false, false
	c.propose(3, put(1, "d"))
	c.settle(instOf(3, 0), among(2, 3, 4))
	c.mustCommit(3, 3, 0, false)
	if !inDeps(c.inst(3, 3, 0).Deps, 0, 0) {
		t.Fatalf("3.0 does not depend on 0.0: %s", in2s(c.inst(3, 3, 0)))
	}
	for _, m := range delayed {
		c.deliver(m)
	}
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.mustCommit(1, 0, 0, false)
	c.checkInvariants()
}
