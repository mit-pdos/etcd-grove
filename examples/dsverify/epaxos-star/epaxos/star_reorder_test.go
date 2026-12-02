package epaxos

// Reordered deliveries within one sender's stream (helper h148 of i76, 2026-12-02). The deployment
// does not deliver a peer's messages in order: replica.replicaListener reads its TCP stream in
// order but hands each message to the run loop from a goroutine of its own (after
// r.Dt.WaitDurationID) and through one channel per message type, and the run loop selects among
// the channels. So any message of a stream may be handled before the ones sent ahead of it. Each
// test below delivers, on one link, a later message before an earlier one, at the places where a
// handler could act on it, and checks agreement and Visibility (checkInvariants) and what the
// late message did. The handlers' guards make each late message a no-op or a Paxos-ordered step:
//   - PreAccept: only at status NONE and an initial bal (a late one after an Accept, a Commit or a
//     Prepare is ignored, as a lost one);
//   - Accept/Commit: a committed copy is final, a lower ballot is refused;
//   - Validate (x, b): only at bal = b; an Accept or Commit at b leaves the coordinator only after
//     every member of Q answered its Validate (causality, not the stream order);
//   - replies: counted only in the phase and at the ballot they answer.

import "testing"

// TestReorderPreAcceptAfterCommit: N = 3, not thrifty. 0.0 (PUT k1) by p0 commits on the fast path
// with p1. p2 receives p0's Commit(0.0) before its PreAccept(0.0), then proposes 2.0 (PUT k1),
// which depends on 0.0, and only then receives the PreAccept. The late PreAccept is ignored:
// p2's copy stays committed with the decided value, and p2 sends no PreAcceptOK.
func TestReorderPreAcceptAfterCommit(t *testing.T) {
	c := newClusterQ(t, 3, 1, 0)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.run(kind("PreAcceptReply"), to(0))
	c.mustCommit(0, 0, 0, false)

	late := c.take(kind("PreAccept"), from(0), to(2))
	if len(late) != 1 {
		t.Fatalf("setup: %d PreAccepts pending to p2", len(late))
	}
	c.run(kind("Commit"), from(0), to(2))
	c.mustCommit(2, 0, 0, false)
	before := in2s(c.inst(2, 0, 0))

	c.propose(2, put(1, "b"))
	if !inDeps(c.inst(2, 2, 0).Deps, 0, 0) {
		t.Fatalf("2.0 does not depend on 0.0: %s", in2s(c.inst(2, 2, 0)))
	}
	c.deliver(late[0])
	if after := in2s(c.inst(2, 0, 0)); after != before {
		t.Fatalf("the late PreAccept changed p2's committed copy: %s -> %s", before, after)
	}
	if k := c.count(kind("PreAcceptReply"), from(2), instOf(0, 0)); k != 0 {
		t.Fatalf("p2 answered the late PreAccept (%d replies)", k)
	}
	c.settle()
	c.checkInvariants()
	for i := int32(0); i < 3; i++ {
		c.mustCommit(i, 2, 0, false)
	}
}

// TestReorderAcceptAfterCommit: N = 3, not thrifty. p1 recovers 0.0 (PUT k1, pre-accepted by p1
// only) with Q = {p1, p2}: Validate, I = {}, Accept(b, c), committed with p2's AcceptOK. p0 (the
// initial coordinator, outside Q) receives p1's Commit(b) before p1's earlier Accept(b) on the same
// stream. The late Accept leaves p0's committed copy as it is (its AcceptOK reaches a coordinator
// already committed).
func TestReorderAcceptAfterCommit(t *testing.T) {
	c := newClusterQ(t, 3, 1, 0)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0))

	c.recoverWith(1, 0, 0, 2)
	c.validate(0, 0, 1, 2)
	lateAcc := c.take(kind("Accept"), from(1), to(0), instOf(0, 0))
	if len(lateAcc) != 1 {
		t.Fatalf("setup: %d Accepts pending to p0", len(lateAcc))
	}
	c.run(kind("Accept"), from(1), to(2))
	c.run(kind("AcceptReply"), to(1))
	c.mustCommit(1, 0, 0, false)

	c.run(kind("Commit"), from(1), to(0))
	c.mustCommit(0, 0, 0, false)
	before := in2s(c.inst(0, 0, 0))
	c.deliver(lateAcc[0])
	if after := in2s(c.inst(0, 0, 0)); after != before {
		t.Fatalf("the late Accept changed p0's committed copy: %s -> %s", before, after)
	}
	c.settle()
	c.checkInvariants()
}

// TestReorderReplyAfterAcceptOK: N = 5, not thrifty. 3.0 (PUT k1) is known to p3 only and 2.0 (PUT
// k1) to p2 only, so p3's and p2's votes on 0.0 (PUT k1) differ from 0.0's initial dependencies.
// p0's slow path starts with the votes of p1 and p3: Accept(0, 0.0, deps {3.0}). p2 and p4 then
// receive the Accept and answer it, and each one's AcceptOK reaches p0 before its own earlier
// PreAcceptOK (same stream). Counted, p2's PreAcceptOK (deps {2.0}) would merge into the
// bookkeeping and send a second Accept at the same ballot with another value; it is ignored (the
// bookkeeping is past the PreAccept phase), and every replica commits 0.0 with {3.0} and not 2.0.
func TestReorderReplyAfterAcceptOK(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(3, put(1, "z"))
	c.drop(instOf(3, 0))
	c.propose(2, put(1, "y"))
	c.drop(instOf(2, 0))

	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0))
	lateP2 := c.take(kind("PreAcceptReply"), from(2), to(0))
	lateP4 := c.take(kind("PreAcceptReply"), from(4), to(0))
	if len(lateP2) != 1 || len(lateP4) != 1 {
		t.Fatalf("setup: PreAcceptOKs of p2, p4: %d, %d", len(lateP2), len(lateP4))
	}
	if !inDeps(lateP2[0].msg.(*PreAcceptReply).Deps, 2, 0) {
		t.Fatalf("setup: p2's vote does not hold 2.0: %v", lateP2[0].msg.(*PreAcceptReply).Deps)
	}
	c.run(kind("PreAcceptReply"), from(1), to(0))
	c.run(kind("PreAcceptReply"), from(3), to(0))
	if c.inst(0, 0, 0).Status != ACCEPTED || !inDeps(c.inst(0, 0, 0).Deps, 3, 0) || inDeps(c.inst(0, 0, 0).Deps, 2, 0) {
		t.Fatalf("setup: p0 did not take the slow path with {3.0}: %s", in2s(c.inst(0, 0, 0)))
	}
	accepts := c.count(kind("Accept"), from(0), instOf(0, 0))
	c.run(kind("Accept"), from(0), toAny(2, 4))
	c.run(kind("AcceptReply"), from(4), to(0)) // p4's AcceptOK before its earlier PreAcceptOK
	c.deliver(lateP4[0])
	c.run(kind("AcceptReply"), from(2), to(0)) // p2's too
	c.deliver(lateP2[0])
	if k := c.count(kind("Accept"), from(0), instOf(0, 0)); k != accepts-2 {
		t.Fatalf("p0 sent another Accept of 0.0 after the late PreAcceptOKs (%d pending, want %d)", k, accepts-2)
	}
	c.mustCommit(0, 0, 0, false)
	c.settle()
	c.checkInvariants()
	for i := int32(0); i < 5; i++ {
		c.mustCommit(i, 0, 0, false)
		if d := c.inst(i, 0, 0).Deps; !inDeps(d, 3, 0) || inDeps(d, 2, 0) {
			t.Fatalf("replica %d committed 0.0 with deps %v, want {3.0}", i, d)
		}
	}
}

// TestReorderValidateHeldBack: N = 5, e = 2 by hand (fast quorum 3: the paper's e, so that a
// Validate is sent with |Q| = 3). 0.0 (PUT k1) by p0 is pre-accepted by p1 only; p1 recovers it at
// b1 with Q = {p1, p3, p4}: |R| = 1 = |Q| - e, Validate to p3 and p4. p4's Validate(b1) is held
// back while everything else among p1, p3, p4 is delivered: p1 sends no Accept or Commit at b1
// (it waits for p4's ValidateOK), so no Validate can arrive behind an Accept or Commit of its
// ballot, whatever the order of the stream. Then p3 recovers 0.0 at b2 > b1 with Q = {p3, p4,
// p2}: no one in Q pre-accepted, Accept(Nop), committed. p4 receives the Commit(b2) and only then
// the held Validate(b1), which it ignores (bal = b2 != b1): its committed Nop is untouched.
func TestReorderValidateHeldBack(t *testing.T) {
	c := newClusterQ(t, 5, 2, 3)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), to(1))
	c.drop(instOf(0, 0))

	c.recoverWith(1, 0, 0, 3, 4)
	held := c.take(kind("Validate"), from(1), to(4), instOf(0, 0))
	if len(held) != 1 {
		t.Fatalf("setup: %d Validates pending to p4", len(held))
	}
	b1 := held[0].msg.(*Validate).Ballot
	c.settle(among(1, 3, 4), instOf(0, 0))
	if k := c.count(kind("Accept"), from(1), instOf(0, 0)) + c.count(kind("Commit"), from(1), instOf(0, 0)); k != 0 {
		t.Fatalf("p1 sent %d Accept/Commit at b1 = %d before p4 answered its Validate", k, b1)
	}
	if lb := c.inst(1, 0, 0).lb; lb == nil || !lb.validating {
		t.Fatalf("setup: p1 is not validating 0.0")
	}

	c.recoverWith(3, 0, 0, 4, 2)
	c.settle(among(2, 3, 4), instOf(0, 0))
	c.mustCommit(3, 0, 0, true)
	c.mustCommit(4, 0, 0, true)
	before := in2s(c.inst(4, 0, 0))
	if c.inst(4, 0, 0).bal == b1 {
		t.Fatalf("setup: p4 still at b1")
	}
	c.deliver(held[0])
	if after := in2s(c.inst(4, 0, 0)); after != before {
		t.Fatalf("the late Validate(b1) changed p4's committed copy: %s -> %s", before, after)
	}
	if k := c.count(kind("ValidateOK"), from(4), instOf(0, 0)); k != 0 {
		t.Fatalf("p4 answered the late Validate(b1)")
	}
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.checkInvariants()
	for _, i := range []int32{1, 2, 3, 4} {
		c.mustCommit(i, 0, 0, true)
	}
}

// TestReorderCommitBeforeValidateOtherRecovery: N = 5, not thrifty. 0.0 (PUT k1) by p0 commits on
// the fast path with p1, p2, p3. p0's Commit to p4 is held back; p1 recovers 0.0 with Q = {p1, p4,
// p2} (p1 and p2 pre-accepted with the initial dependencies, p0 outside Q: Validate to p4 and p2).
// p4, having joined b1, then receives p0's Commit at the initial ballot (sent before p1's Prepare,
// on another stream): refused, its ballot is below bal, so p1's Validate(b1) meets p4's copy
// undecided (the proof's VU); the recovery accepts and commits the decided value.
func TestReorderCommitBeforeValidateOtherRecovery(t *testing.T) {
	c := newClusterQ(t, 5, 2, 0)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2, 3))
	c.drop(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), to(0))
	c.mustCommit(0, 0, 0, false)
	lateCommit := c.take(kind("Commit"), from(0), to(4))
	c.drop(kind("Commit"), from(0))

	c.recoverWith(1, 0, 0, 4, 2)
	c.deliver(lateCommit[0])
	if committed(c.inst(4, 0, 0)) {
		t.Fatalf("p4 took the initial ballot's Commit after joining b1: %s", in2s(c.inst(4, 0, 0)))
	}
	c.settle(among(1, 2, 4), instOf(0, 0))
	c.settle(not(toAny(0)), not(fromAny(0)))
	c.checkInvariants()
	for _, i := range []int32{0, 1, 2, 4} {
		c.mustCommit(i, 0, 0, false)
	}
}
