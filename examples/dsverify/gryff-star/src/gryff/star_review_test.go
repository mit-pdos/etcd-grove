package gryff

// The independent review's scenarios (helper h137 of i76, notes/epaxos-optimized-quorum-plan.md
// §13): each catches a mutant of Fig. 5's handlers that the rest of the package's tests let pass.
// Where a line only matters in EPaxos*'s optimized protocol (n < 2e + f + 1), which gryff-star
// runs at N = 3 only (configureQuorums), and where the line is unreachable or immaterial at N = 3,
// the scenario sets e = 2 at N = 5 by hand (fast quorum 3 of 5, the optimum) with no Gryff write,
// so that the base (plan §9.3) plays no part: it checks the handler's generic code, as M0's review
// did for epaxos-star (plan §8.5).

import (
	"testing"

	"gryff/src/epaxosproto"
)

// withE sets e (the fast quorum's failures) at every replica.
func (c *tcluster) withE(e int) *tcluster {
	for i := range c.e {
		c.e[i].fastE = e
	}
	return c
}

// recoverQ has replica i recover instance q.k with the recovery quorum i, members...: its Prepare
// reaches the members only (the others are lost), and their RecoverOKs reach i.
func (c *tcluster) recoverQ(i, q, k int32, members ...int32) {
	c.recover(i, q, k)
	c.settle(kind("Prepare"), from(i), toAny(members...), instOf(q, k))
	c.drop(kind("Prepare"), from(i), instOf(q, k))
	c.settle(kind("PrepareReply"), fromAny(members...), to(i), instOf(q, k))
}

// validateQ delivers replica i's Validate of q.k to the members and their ValidateOKs to i.
func (c *tcluster) validateQ(i, q, k int32, members ...int32) {
	c.settle(kind("Validate"), from(i), toAny(members...), instOf(q, k))
	c.settle(kind("ValidateOK"), fromAny(members...), to(i), instOf(q, k))
}

// TestReviewWaitingThreshold (N = 5, e = 2 by hand: fast quorum 3, |Q| = 3, n - f - e = 1;
// M0's TestH104WaitingThreshold for gryff): l. 74 aborts a recovery on Waiting(id', k') only if
// k' > n - f - e (Lemma 12); aborting on k' = n - f - e (the baseline's rule, sound only for
// n >= 2e + f + 1) is not. id = 0.0 (CAS on key 1 by 0) takes the fast path with 1 and 2; id' =
// 3.0 (CAS on key 1 by 3, not knowing id) is pre-accepted by 4 only; 4 recovers id' with Q' =
// {4, 0, 1} (|R'| = 1 = |Q'| - e, I' = {id}, id's coordinator 0 in Q') and sends Waiting(id', 1).
// 2 then recovers id with Q = {2, 1, 3}: I = {id'}, |R| = 2; it must wait (1 is not > 1), not
// decide a no-op, since 0 committed id with its payload.
// (At gryff-star's own configurations the threshold is immaterial to safety: at N = 4, 5 the
// protocol is the baseline, where any Waiting justifies the abort (Lemma 9), and at N = 3 no
// recovery of a conflicting id' with id' not in D(id) and id not in initDep(id') can have
// |R'| >= 1 once id took the fast path with the leader and its one peer.)
func TestReviewWaitingThreshold(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), to(4))
	c.drop(kind("PreAccept"), from(3))
	c.drop(kind("PreAcceptReply"), to(3))

	// 4 recovers id' = 3.0 with Q' = {4, 0, 1}
	c.recoverQ(4, 3, 0, 0, 1)
	c.validateQ(4, 3, 0, 0, 1)
	if n := c.count(kind("Waiting"), from(4)); n == 0 {
		t.Fatalf("4 sent no Waiting for 3.0:\n%s", c.summary())
	}
	if k := c.inst(4, 3, 0).waitingK; k != 1 {
		t.Fatalf("Waiting k = %d, want 1", k)
	}

	// 0 takes the fast path for id = 0.0
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("0 did not commit 0.0 on the fast path:\n%s", c.summary())
	}
	c.drop(kind("ECommit"), from(0))

	// 2 receives Waiting(3.0, 1), then recovers 0.0 with Q = {2, 1, 3}
	c.settle(kind("Waiting"), from(4), to(2))
	c.recoverQ(2, 0, 0, 1, 3)
	c.validateQ(2, 0, 0, 1, 3)
	if lb := c.inst(2, 0, 0).lb; !lb.waiting || lb.rmax != 2 || len(lb.invReplica) != 1 {
		t.Fatalf("2 is not waiting on 3.0 with |R| = 2: %s\n%s", instString(c.inst(2, 0, 0)), c.summary())
	}
	c.settle(not(fromAny(0)), not(toAny(0)), not(kind("Waiting")))
	if in := c.inst(2, 0, 0); isNop(in.Cmds) {
		t.Fatalf("2 decided 0.0 as a no-op (%s) although 0 committed it on the fast path", instString(in))
	}
	c.check()
}

// mustDecide fails unless replica i has accepted or committed q.k as a no-op (nop) or with a
// command (!nop).
func (c *tcluster) mustDecide(i, q, k int32, nop bool) {
	c.t.Helper()
	in := c.inst(i, q, k)
	if in == nil || (in.Status != epaxosproto.ACCEPTED && !committed(in)) || isNop(in.Cmds) != nop {
		s := "<nil>"
		if in != nil {
			s = instString(in)
		}
		c.t.Fatalf("replica %d: %d.%d is %s, want it decided (no-op %v)\n%s", i, q, k, s, nop, c.summary())
	}
}

// TestReviewLemma11 (N = 5, e = 2 by hand; M0's TestStarLemma11): 0.0 (CAS on key 1 by 0) is
// pre-accepted by 1 only; 4.0 (CAS on key 1 by 4) by 2 and 3 only; 0 and 4 are cut off. 1
// recovers 0.0 with Q = {1, 2, 3}: |R_max| = 1 = |Q| - e, and 2, 3 report 4.0 (not committed,
// initial deps without 0.0), whose initial coordinator 4 is not in Q: a no-op at once (l. 65's
// second disjunct, Lemma 11). Then 2 recovers 4.0 with Q = {2, 3, 1}: I is empty (0.0 is a
// committed no-op), and 4.0 is accepted with its command. (At N = 3, the only configuration of
// gryff-star where n < 2e + f + 1, the disjunct never holds: an instance of I whose coordinator
// is not in Q would be the recovered instance's own coordinator's, which is in D or has the
// recovered instance in its initial deps.)
func TestReviewLemma11(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0), from(0))
	c.propose(4, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(4), toAny(2, 3))
	c.drop(instOf(4, 0), from(4))
	c.drop(to(0))
	c.drop(to(4))
	c.isolate(0)
	c.isolate(4)

	c.recoverQ(1, 0, 0, 2, 3)
	c.validateQ(1, 0, 0, 2, 3)
	if lb := c.inst(1, 0, 0).lb; lb.rmax != 1 || len(lb.invReplica) != 1 || lb.invReplica[0] != 4 {
		t.Fatalf("1's recovery of 0.0: |R_max| = %d, I = %v.%v, want 1 and {4.0}\n%s", lb.rmax, lb.invReplica, lb.invInstance, c.summary())
	}
	if lb := c.inst(1, 0, 0).lb; lb.waiting {
		t.Fatalf("1 waits on %v instead of deciding a no-op by Lemma 11", lb.invReplica)
	}
	c.mustDecide(1, 0, 0, true)
	c.settle(instOf(0, 0))
	if !committed(c.inst(1, 0, 0)) {
		t.Fatalf("0.0 not committed:\n%s", c.summary())
	}
	c.recoverQ(2, 4, 0, 3, 1)
	c.settle(instOf(4, 0))
	c.mustDecide(2, 4, 0, false)
	if !committed(c.inst(2, 4, 0)) {
		t.Fatalf("4.0 not committed:\n%s", c.summary())
	}
	c.check()
}

// TestReviewLemma11Rmax (N = 5, e = 2 by hand): Lemma 11's abort needs |R_max| = |Q| - e exactly.
// 0.0 (CAS on key 1 by 0) takes the fast path with 1 and 2; 4.0 (CAS on key 1 by 4) is
// pre-accepted by 3 only. 1 recovers 0.0 with Q = {1, 2, 3}: |R_max| = 2 > |Q| - e, and 3 reports
// 4.0 (coordinator 4 not in Q): the recovery must wait (4.0 may still commit after 0.0), not
// decide a no-op against 0's fast commit.
func TestReviewLemma11Rmax(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(4, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(4), to(3))
	c.drop(instOf(4, 0), from(4))
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("0 did not commit 0.0 on the fast path:\n%s", c.summary())
	}
	c.drop(from(0))
	c.isolate(0)
	c.drop(to(4))
	c.isolate(4)

	c.recoverQ(1, 0, 0, 2, 3)
	c.validateQ(1, 0, 0, 2, 3)
	if lb := c.inst(1, 0, 0).lb; !lb.waiting || lb.rmax != 2 {
		t.Fatalf("1 is not waiting with |R_max| = 2: %s\n%s", instString(c.inst(1, 0, 0)), c.summary())
	}
	c.settle(not(kind("Waiting")))
	if in := c.inst(1, 0, 0); isNop(in.Cmds) {
		t.Fatalf("1 decided 0.0 as a no-op (%s) although 0 committed it on the fast path", instString(in))
	}
	c.check()
}

// waitSetup (N = 5, e = 2 by hand; M0's waitSetup): 3.0 (CAS on key 1 by 3) is pre-accepted by 4
// (its PreAccept to 1 is held); 0.0 (CAS on key 1 by 0) by 2 only. 4 recovers 0.0 with Q = {4, 3,
// 2}: |R| = 1 = |Q| - e; 3 and 4 report 3.0 (not committed, initial deps without 0.0), whose
// coordinator 3 is in Q: Waiting (l. 68), and 4 waits.
func reviewWaitSetup(t *testing.T) *tcluster {
	c := newCluster(t, 5).withE(2)
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), to(4))
	c.drop(kind("PreAccept"), from(3), toAny(0, 2))
	c.held[3][1] = true                              // 3.0's PreAccept to 1, for later
	c.settle(kind("PreAcceptReply"), from(4), to(3)) // one equal vote: neither path yet
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(2))
	c.drop(instOf(0, 0), from(0))

	c.recoverQ(4, 0, 0, 3, 2)
	c.validateQ(4, 0, 0, 3, 2)
	if lb := c.inst(4, 0, 0).lb; !lb.waiting {
		t.Fatalf("4 is not waiting: %s (I %v)\n%s", instString(c.inst(4, 0, 0)), lb.invReplica, c.summary())
	}
	c.drop(kind("Waiting"))
	return c
}

// TestReviewWaitInvalidatingCommit: from reviewWaitSetup, 3.0 takes the fast path with 4 and 1
// (neither knows 0.0), and its Commit reaches 4: 3.0 is committed, not a no-op, without 0.0 in its
// deps, so it invalidates 0.0, whose recovery decides a no-op (l. 70-71).
func TestReviewWaitInvalidatingCommit(t *testing.T) {
	c := reviewWaitSetup(t)
	c.held[3][1] = false
	c.settle(kind("PreAccept"), from(3), to(1))
	c.settle(kind("PreAcceptReply"), fromAny(1, 4), to(3), instOf(3, 0))
	if !committed(c.inst(3, 3, 0)) {
		t.Fatalf("3 did not commit 3.0 on the fast path:\n%s", c.summary())
	}
	c.settle(kind("ECommit"), from(3), to(4))
	if c.inst(4, 0, 0).lb.waiting {
		t.Fatalf("4 still waits after 3.0's invalidating commit")
	}
	c.mustDecide(4, 0, 0, true)
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.check()
}

// TestReviewWaitLateRecoverOKFromInitialCoordinator: from reviewWaitSetup, the RecoverOK of 0.0's
// initial coordinator 0 (outside Q, never committed 0.0) reaches 4 late: l. 76, a no-op (l. 79).
func TestReviewWaitLateRecoverOKFromInitialCoordinator(t *testing.T) {
	c := reviewWaitSetup(t)
	b := c.inst(4, 0, 0).lb.ballot
	c.onReplica(0, "handlePrepare", func() { c.e[0].handlePrepare(&epaxosproto.Prepare{LeaderId: 4, Replica: 0, Instance: 0, Ballot: b}) })
	c.settle(kind("PrepareReply"), from(0), to(4))
	if c.inst(4, 0, 0).lb.waiting {
		t.Fatalf("4 still waits after the initial coordinator's RecoverOK")
	}
	c.mustDecide(4, 0, 0, true)
	c.settle(not(toAny(1)), not(fromAny(1)))
	c.check()
}

// TestReviewWaitLateRecoverOKCommitted: as reviewWaitSetup, but 0.0 took the fast path (0 with 1
// and 2; only 0 learns it). 4's recovery with {4, 3, 2} waits on 3.0; 0's RecoverOK (outside Q,
// committed) arrives late: l. 77, Commit with 0's value.
func TestReviewWaitLateRecoverOKCommitted(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), to(4))
	c.drop(instOf(3, 0), from(3))
	c.drop(instOf(3, 0), to(3))
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("0 did not commit 0.0 on the fast path:\n%s", c.summary())
	}
	c.drop(kind("ECommit"), from(0))

	c.recoverQ(4, 0, 0, 3, 2)
	c.validateQ(4, 0, 0, 3, 2)
	if !c.inst(4, 0, 0).lb.waiting {
		t.Fatalf("4 is not waiting:\n%s", c.summary())
	}
	c.drop(kind("Waiting"))
	b := c.inst(4, 0, 0).lb.ballot
	c.onReplica(0, "handlePrepare", func() { c.e[0].handlePrepare(&epaxosproto.Prepare{LeaderId: 4, Replica: 0, Instance: 0, Ballot: b}) })
	c.settle(kind("PrepareReply"), from(0), to(4))
	if !committed(c.inst(4, 0, 0)) || isNop(c.inst(4, 0, 0).Cmds) {
		t.Fatalf("4 did not commit 0's value: %s", instString(c.inst(4, 0, 0)))
	}
	c.settle(not(toAny(1)), not(fromAny(1)))
	c.check()
}

// TestReviewWaitingAbort (N = 5, e = 2 by hand, n - f - e = 1): 0.0 (CAS on key 1 by 0) is
// pre-accepted by 1; 4.0 (CAS on key 1 by 4) by 2 and 3; 0 and 4 are cut off. 2 recovers 4.0
// with {2, 3, 1}: |R'| = 2, I' = {0.0}: Waiting(4.0, 2) (l. 68), and it waits on 0.0. 1 recovers
// 0.0 with {1, 4, 2} (with 3 instead of 4, 4.0's coordinator would be outside Q and Lemma 11
// would decide): |R| = 1 = |Q| - e, I = {4.0}, whose coordinator 4 is in Q: it would wait, and 0.0
// and 4.0 would wait on each other; but 1 has received Waiting(4.0, 2), 2 > n - f - e: 0.0 did
// not take the fast path (Lemma 12), a no-op (l. 74-75). 2's wait then ends at l. 72: 4.0 is
// accepted with its command.
func TestReviewWaitingAbort(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0), from(0))
	c.propose(4, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(4), toAny(2, 3))
	c.drop(instOf(4, 0), from(4))
	c.drop(instOf(4, 0), to(4)) // 4 never learns its votes: 4.0 is decided by 2's recovery
	c.drop(to(0))
	c.isolate(0)

	c.recoverQ(2, 4, 0, 3, 1)
	c.validateQ(2, 4, 0, 3, 1)
	if lb := c.inst(2, 4, 0).lb; !lb.waiting || lb.rmax != 2 {
		t.Fatalf("2 is not waiting with |R'| = 2: %s\n%s", instString(c.inst(2, 4, 0)), c.summary())
	}
	c.settle(kind("Waiting"), from(2), to(1))
	c.drop(kind("Waiting"))

	c.recoverQ(1, 0, 0, 4, 2)
	c.validateQ(1, 0, 0, 4, 2)
	if c.inst(1, 0, 0).lb.waiting {
		t.Fatalf("1 waits on 4.0 although it received Waiting(4.0, 2)")
	}
	c.mustDecide(1, 0, 0, true)
	c.drop(kind("Waiting"))
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.mustDecide(1, 0, 0, true)
	if !committed(c.inst(2, 4, 0)) || isNop(c.inst(2, 4, 0).Cmds) {
		t.Fatalf("2 did not commit 4.0 with its command (l. 72): %s\n%s", instString(c.inst(2, 4, 0)), joinLog(c.log))
	}
	c.check()
}

// TestReviewValidateCommittedInvalidating (N = 5, e = 2 by hand): a ValidateOK that reports a
// committed invalidating instance ends the recovery at once with a no-op (l. 65's first
// disjunct), even if the coordinator has not committed that instance itself (l. 70 reads the
// coordinator's own copy, so without l. 65 it would wait). 3.0 (CAS on key 1 by 3) takes the fast
// path with 4 and 1, and only 3 learns it; 0.0 (CAS on key 1 by 0) is pre-accepted by 2 only. 4
// recovers 0.0 with Q = {4, 3, 2}: |R| = 1 = |Q| - e, and 3 reports 3.0 committed, not a no-op,
// without 0.0 in its deps.
func TestReviewValidateCommittedInvalidating(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), toAny(1, 4))
	c.drop(kind("PreAccept"), from(3))
	c.settle(kind("PreAcceptReply"), to(3), instOf(3, 0))
	if !committed(c.inst(3, 3, 0)) {
		t.Fatalf("3 did not commit 3.0 on the fast path:\n%s", c.summary())
	}
	c.drop(kind("ECommit"), from(3))
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(2))
	c.drop(instOf(0, 0), from(0))
	c.isolate(0)

	c.recoverQ(4, 0, 0, 3, 2)
	c.validateQ(4, 0, 0, 3, 2)
	if lb := c.inst(4, 0, 0).lb; lb.waiting {
		t.Fatalf("4 waits on %v.%v although 3 reported 3.0 committed and invalidating", lb.invReplica, lb.invInstance)
	}
	c.mustDecide(4, 0, 0, true)
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.check()
}

// TestReviewFastRuleSeq (N = 5, e = 2 by hand: fast quorum 3): the fast rule (l. 22) compares the
// whole of D with initDep, seq included: votes whose deps equal the initial ones but whose seq is
// higher are not a fast quorum. w = 2.0 (CAS on key 1 by 2) is pre-accepted by 1 only. y = 3.0
// (CAS on key 1 by 3) is pre-accepted by 0 (seq 0, no deps) and 1 (seq 1, deps {2.0}): slow path,
// and its Accept (seq 1) reaches 4 only. id = 0.0 (CAS on key 1 by 0, initial seq 1, deps {3.0}) is
// pre-accepted by 3 and 4, which know y with seq 1 but not w: their votes have id's initial deps
// and seq 2. 0 must not commit id on the fast path: a recovery from {3, 4, 1} finds no vote equal
// to initDep (l. 57) and decides a no-op.
func TestReviewFastRuleSeq(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(2, cas(1, 0, 6))
	c.settle(kind("PreAccept"), from(2), to(1))
	c.drop(instOf(2, 0), from(2))
	c.drop(instOf(2, 0), to(2))
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), toAny(0, 1))
	c.drop(kind("PreAccept"), from(3))
	c.settle(kind("PreAcceptReply"), to(3), instOf(3, 0))
	if in := c.inst(3, 3, 0); in.Status != epaxosproto.ACCEPTED || in.Seq != 1 {
		t.Fatalf("3 did not take the slow path for 3.0 with seq 1: %s\n%s", instString(in), c.summary())
	}
	c.settle(kind("EAccept"), from(3), to(4))
	c.drop(instOf(3, 0))

	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(3, 4))
	c.drop(kind("PreAccept"), from(0))
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	c.drop(from(0))
	c.isolate(0)
	c.recoverQ(3, 0, 0, 4, 1)
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.mustDecide(3, 0, 0, true)
	c.check()
}

// TestReviewValidateRegistersPayload (N = 5, e = 2 by hand; M0's TestStarValidateStoresPayload):
// Validate stores c as cmd[id] at the recovery quorum (l. 83), so a conflicting command proposed
// there afterwards depends on id. 0.0 (CAS on key 1 by 0) is pre-accepted by 1 only; 1 recovers
// it with Q = {1, 2, 3}: |R| = 1 = |Q| - e, I empty, so it accepts 0.0 with its initial deps; its
// Accepts are delayed. 2, which knows 0.0 only from the Validate, proposes 2.0 (CAS on key 1) and
// takes the fast path with 3 and 4: 2.0 must have 0.0 in its deps (0.0's do not hold 2.0).
func TestReviewValidateRegistersPayload(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0), from(0))
	c.drop(instOf(0, 0), to(0))
	c.isolate(0)
	c.recoverQ(1, 0, 0, 2, 3)
	c.validateQ(1, 0, 0, 2, 3)
	if in := c.inst(1, 0, 0); in.Status != epaxosproto.ACCEPTED || isNop(in.Cmds) {
		t.Fatalf("1 did not accept 0.0 with its command: %s\n%s", instString(in), c.summary())
	}
	c.held[1][2], c.held[1][3], c.held[1][4] = true, true, true // 1's Accepts are slow

	c.propose(2, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(2), toAny(3, 4))
	c.drop(kind("PreAccept"), from(2))
	c.settle(kind("PreAcceptReply"), to(2), instOf(2, 0))
	if in := c.inst(2, 2, 0); !committed(in) || in.Deps[0] < 0 {
		t.Fatalf("2 committed 2.0 as %s, without 0.0 in its deps (or not on the fast path)", instString(in))
	}
	c.held[1][2], c.held[1][3], c.held[1][4] = false, false, false
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.check()
}

// TestReviewPreAcceptAfterJoin (N = 5, e = 1, the configured fast quorum 4): a replica that joined
// a recovery ballot no longer pre-accepts (l. 12: bal[id] = 0). 0.0 (CAS on key 1 by 0) is
// proposed, its PreAccepts delayed; 1 recovers it with Q = {1, 2, 3}, none of which knows it: a
// no-op (l. 80), whose Accepts are delayed. 0's PreAccepts then reach 2, 3, 4: 2 and 3 must not
// answer (they promised the recovery's ballot), so 0 does not commit 0.0 on the fast path against
// the recovery's no-op.
func TestReviewPreAcceptAfterJoin(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, cas(1, 0, 7))
	c.held[0][1], c.held[0][2], c.held[0][3], c.held[0][4] = true, true, true, true
	c.recoverQ(1, 0, 0, 2, 3)
	c.mustDecide(1, 0, 0, true)
	c.held[1][2], c.held[1][3], c.held[1][4] = true, true, true
	c.held[0][2], c.held[0][3], c.held[0][4] = false, false, false
	c.drop(kind("PreAccept"), from(0), to(1))
	c.settle(kind("PreAccept"), from(0))
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if committed(c.inst(0, 0, 0)) {
		t.Fatalf("0 committed 0.0 on the fast path with replicas that had joined the recovery: %s", instString(c.inst(0, 0, 0)))
	}
	c.heal()
	c.settle()
	c.check()
}

// TestReviewFastPathAfterJoin (N = 5, e = 1): a leader that joined a recovery ballot takes no fast
// path (l. 20: bal[id] = 0; what l. 56 relies on). 0.0 (CAS on key 1 by 0) is pre-accepted by 1, 2
// and 3, their replies delayed; 4 recovers it with Q = {4, 0, 1}: 0 is in Q, a no-op (l. 56). The
// replies then reach 0, which must not commit 0.0 on the fast path.
func TestReviewFastPathAfterJoin(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2, 3))
	c.drop(kind("PreAccept"), from(0))
	c.held[1][0], c.held[2][0], c.held[3][0] = true, true, true
	c.recover(4, 0, 0)
	c.settle(kind("Prepare"), from(4), toAny(0, 1), instOf(0, 0))
	c.drop(kind("Prepare"), from(4))
	c.held[1][0] = false
	c.settle(kind("PrepareReply"), fromAny(0, 1), to(4), instOf(0, 0))
	c.mustDecide(4, 0, 0, true)
	c.held[1][4], c.held[4][1], c.held[4][2], c.held[4][3] = true, true, true, true
	c.held[2][0], c.held[3][0] = false, false
	c.held[4][0] = true
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if committed(c.inst(0, 0, 0)) {
		t.Fatalf("0 committed 0.0 on the fast path after joining the recovery's ballot: %s", instString(c.inst(0, 0, 0)))
	}
	c.heal()
	c.settle()
	c.check()
}

// TestReviewWaitingAbortSelf (N = 5, e = 2 by hand): l. 74 counts the coordinator's own Waiting
// messages (self-addressed messages are delivered). As TestReviewWaitingAbort, but 2 recovers both
// instances: 4.0 with {2, 3, 1} (|R'| = 2, waits on 0.0, Waiting(4.0, 2) to all and to itself),
// then 0.0 with {2, 1, 4} (|R| = 1, I = {4.0}): its own Waiting(4.0, 2) ends the wait with a no-op;
// otherwise each recovery would wait for the other.
func TestReviewWaitingAbortSelf(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0), from(0))
	c.propose(4, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(4), toAny(2, 3))
	c.drop(instOf(4, 0), from(4))
	c.drop(instOf(4, 0), to(4))
	c.drop(to(0))
	c.isolate(0)

	c.recoverQ(2, 4, 0, 3, 1)
	c.validateQ(2, 4, 0, 3, 1)
	if lb := c.inst(2, 4, 0).lb; !lb.waiting || lb.rmax != 2 {
		t.Fatalf("2 is not waiting with |R'| = 2: %s\n%s", instString(c.inst(2, 4, 0)), c.summary())
	}
	c.drop(kind("Waiting"))
	c.recoverQ(2, 0, 0, 1, 4)
	c.validateQ(2, 0, 0, 1, 4)
	c.mustDecide(2, 0, 0, true)
	c.drop(kind("Waiting"))
	c.settle(not(toAny(0)), not(fromAny(0)))
	if !committed(c.inst(2, 4, 0)) || isNop(c.inst(2, 4, 0).Cmds) {
		t.Fatalf("2 did not commit 4.0 with its command (l. 72): %s", instString(c.inst(2, 4, 0)))
	}
	c.check()
}

// TestReviewRecoverySeqInR (N = 5, e = 2 by hand; M0's TestReviewRecoverySeqInR): R (l. 57) holds
// the votes equal to initDep in the whole of D, seq included. y = 3.0 (CAS on key 1 by 3) is
// pre-accepted by 0 (seq 0) and 4 (which knows 4.0: deps {4.0}, seq 1): slow path, accepted at 3
// only with seq 1. id = 0.0 (CAS on key 1 by 0; initial seq 1, deps {3.0}) takes the fast path
// with 1 and 2; 3's vote has id's initial deps but seq 2. 3 recovers id with Q = {3, 1, 2}: R =
// {1, 2}, not 3, whose vote, the first in Q, would decide seq 2 against 0's fast commit.
func TestReviewRecoverySeqInR(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(4, cas(1, 0, 9))
	c.drop(instOf(4, 0))
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), toAny(0, 4))
	c.drop(kind("PreAccept"), from(3))
	c.settle(kind("PreAcceptReply"), from(4), to(3), instOf(3, 0))
	c.settle(kind("PreAcceptReply"), from(0), to(3), instOf(3, 0))
	if in := c.inst(3, 3, 0); in.Status != epaxosproto.ACCEPTED || in.Seq != 1 {
		t.Fatalf("3 did not take the slow path for 3.0 with seq 1: %s\n%s", instString(in), c.summary())
	}
	c.drop(instOf(3, 0))

	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2, 3))
	c.drop(kind("PreAccept"), from(0))
	c.held[3][0] = true
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if in := c.inst(0, 0, 0); !committed(in) {
		t.Fatalf("0 did not commit 0.0 on the fast path:\n%s", c.summary())
	}
	if in := c.inst(3, 0, 0); in.Seq != 2 || in.Deps != c.inst(0, 0, 0).Deps {
		t.Fatalf("3's vote is %s, want 0.0's deps with seq 2", instString(in))
	}
	c.drop(from(0))
	c.isolate(0)
	c.recoverQ(3, 0, 0, 1, 2)
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.check()
}

// TestReviewRecoveryDepsInR (N = 5, e = 2 by hand): as TestReviewRecoverySeqInR for deps: a vote
// with the initial seq but more deps is not in R. 0 knows y = 3.0 (seq 0); 4 knows only its own x
// = 4.0 (seq 0). id = 0.0 (CAS on key 1 by 0; initial seq 1, deps {3.0}) takes the fast path with 1
// and 2; 4's vote is seq 1, deps {3.0, 4.0}. 4 recovers id with Q = {4, 1, 2}: R = {1, 2}, and it
// waits on x (I = {4.0}); with 4's vote in R (the first in Q) it would validate deps {3.0, 4.0}
// (I empty, x being in D) and decide them against 0's fast commit.
func TestReviewRecoveryDepsInR(t *testing.T) {
	c := newCluster(t, 5).withE(2)
	c.propose(3, cas(1, 0, 8))
	c.settle(kind("PreAccept"), from(3), to(0))
	c.drop(instOf(3, 0))
	c.propose(4, cas(1, 0, 9))
	c.drop(instOf(4, 0))
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), from(0), toAny(1, 2, 4))
	c.drop(kind("PreAccept"), from(0))
	c.held[4][0] = true
	c.settle(kind("PreAcceptReply"), to(0), instOf(0, 0))
	if in := c.inst(0, 0, 0); !committed(in) {
		t.Fatalf("0 did not commit 0.0 on the fast path:\n%s", c.summary())
	}
	if in := c.inst(4, 0, 0); in.Seq != c.inst(0, 0, 0).Seq || in.Deps == c.inst(0, 0, 0).Deps {
		t.Fatalf("4's vote is %s, want 0.0's seq with more deps", instString(in))
	}
	c.drop(from(0))
	c.isolate(0)
	c.recoverQ(4, 0, 0, 1, 2)
	c.validateQ(4, 0, 0, 1, 2)
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.check()
}
