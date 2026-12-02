package epaxos

// EPaxos's fast quorum F + floor((F+1)/2) (3 of 5) with the simplified recovery: a recovery that
// sees fewer than F pre-accepted copies runs Phase 1 again (sub-case 5), where EPaxos's optimized
// protocol would try to pre-accept the copy it saw (TryPreAccept, the dead sub-case 4). Copy this file
// and cluster_test.go into epaxos/ at imdea-software/swiftpaxos@35c6936.
// The schedules are from dsverify-lab's review of its fix R-FQ (kits/epaxos-net/dev/d2-review).

import "testing"

// TestOptimizedFastQuorumRecoveryAgreement: two replicas commit instance 0.0 with different
// dependencies. The recovering replica is itself one of the two fast acceptors, so its own reply
// (which upstream gives the new ballot, making it dominate) carries the true pre-accepted attributes:
// the schedule does not depend on that reply's ballot.
// 0 proposes 0.0 (PUT k1 "a"); 1 and 2 pre-accept it identically; 0 fast-commits on 2 replies
// (3 of 5 with itself); its Commits are lost. 3 proposes 3.0 (PUT k1 "z"); only 2 pre-accepts
// it (deps[0] = 0 there). 2 recovers 0.0 with prepare quorum {2, 3, 4}: one pre-accepted reply
// (its own) -> sub-case 5 -> Phase 1 at ballot 7 computes deps[3] = 0 -> slow path -> commit.
func TestOptimizedFastQuorumRecoveryAgreement(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), to(0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("setup: 0 did not fast-commit: %s", instString(c.inst(0, 0, 0)))
	}
	t.Logf("0 committed 0.0 = %s", instString(c.inst(0, 0, 0)))
	c.drop(kind("Commit"))

	c.propose(3, put(1, "z"))
	c.run(kind("PreAccept"), from(3), to(2))
	c.drop(instOf(3, 0))

	c.r[2].Alive[0], c.r[2].Alive[1] = false, false
	c.recover(2, 0, 0)
	c.run(kind("Prepare"), from(2), toAny(3, 4))
	c.drop(kind("Prepare"))
	c.run(kind("PrepareReply"), to(2))
	c.settle(among(2, 3, 4))
	if !committed(c.inst(2, 0, 0)) {
		t.Fatalf("2 did not commit 0.0: %s", instString(c.inst(2, 0, 0)))
	}
	t.Logf("2 committed 0.0 = %s", instString(c.inst(2, 0, 0)))
	if e := c.agreementError(); e != "" {
		t.Fatal(e)
	}
}

// TestOptimizedFastQuorumRecoveryDivergentState: the same, carried to the store. 0 fast-commits 0.0 (PUT k1 "a") with 1, 2 (Commits lost). 3 proposes
// 3.0 (PUT k1 "z") to 4 and 2; 2 knows 0.0, so 3.0 commits (slow path) with deps[0] = 0. 2 then
// recovers 0.0 with {2, 3, 4}: sub-case 5, Phase 1 adds deps[3] = 0 and seq above 3.0's. Every
// replica but 0 orders 3.0 before 0.0 (one SCC, by seq): k1 = "a"; replica 0 has 0.0 without the
// dependency and executes 0.0 then 3.0: k1 = "z".
func TestOptimizedFastQuorumRecoveryDivergentState(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), toAny(1, 2))
	c.drop(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), to(0))
	c.drop(kind("Commit"))
	c.r[3].Alive[0], c.r[3].Alive[1] = false, false
	c.propose(3, put(1, "z"))
	c.settle(among(2, 3, 4))
	if !committed(c.inst(3, 3, 0)) {
		t.Fatalf("3.0 not committed: %s", instString(c.inst(3, 3, 0)))
	}
	c.r[2].Alive[0], c.r[2].Alive[1] = false, false
	c.recover(2, 0, 0)
	c.settle(among(2, 3, 4))
	for i := 0; i < 5; i++ {
		for q := 0; q < 5; q++ {
			c.r[i].Alive[q] = q != i
		}
	}
	c.r[2].bcastCommit(0, 0)
	c.r[3].bcastCommit(3, 0)
	c.collect()
	c.settle()
	for i := int32(0); i < 5; i++ {
		c.execAll(i)
		t.Logf("replica %d: 0.0 %s | 3.0 %s | k1 = %q", i, instString(c.inst(i, 0, 0)), instString(c.inst(i, 3, 0)), c.value(i, 1))
	}
	v0 := c.value(0, 1)
	for i := int32(1); i < 5; i++ {
		if v := c.value(i, 1); v != v0 {
			t.Fatalf("divergent state: replica 0 has k1 = %q, replica %d has %q", v0, i, v)
		}
	}
}
