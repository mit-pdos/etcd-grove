package epaxos

// issues/epaxos-optimized-fast-quorum-recovery-diverges.md (fastquorum_test.go there, written for
// upstream imdea-software/swiftpaxos@35c6936): with EPaxos's optimized fast quorum
// F + floor((F+1)/2) (3 of 5) and a recovery that, seeing fewer than F pre-accepted copies, starts
// over (the fork's explicit prepare, sub-case 5), a fast-committed command is committed again
// with other dependencies and the stores diverge. Here on the fork with its quorum set to 3 of 5
// (configureQuorums(2, 3): R-FQ undone). The fork's R-FQ (fast quorum 2F, fix_fq_test.go) avoids
// it by giving up the optimized quorum; EPaxos*'s recovery (Ryabinin, Gotsman, Sutra, OPODIS'25,
// Fig. 5) is correct with it. The schedules are the issue's; where the issue's stop at the
// recovery's commit, these heal the live replicas (heal) so that a recovery that must wait (Fig. 5
// l. 69) also ends.

import "testing"

// optimized sets every replica's fast quorum to 3 of 5 (e = 2, EPaxos*'s optimum for n = 5).
func optimized(c *tcluster) {
	for _, r := range c.r {
		r.configureQuorums(2, 3)
	}
}

// TestOptimizedFastQuorumRecoveryAgreement: 0 proposes 0.0 (PUT k1 "a"); 1 and 2 pre-accept it with
// its initial attributes; 0 fast-commits on 2 replies (3 of 5 with itself); its Commits are lost.
// 3 proposes 3.0 (PUT k1 "z"); only 2 pre-accepts it (deps[0] = 0 there). 2 recovers 0.0 with the
// quorum {2, 3, 4} (0 and 1 are down from here on). Every commit of 0.0 must be 0's.
func TestOptimizedFastQuorumRecoveryAgreement(t *testing.T) {
	c := newCluster(t, 5)
	optimized(c)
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
	if !c.heal(20, 2, 3, 4) {
		t.Fatalf("2, 3, 4 did not commit every instance")
	}
	t.Logf("2 committed 0.0 = %s", instString(c.inst(2, 0, 0)))
	if e := c.agreementError(); e != "" {
		t.Fatal(e)
	}
	if e := c.depsError(); e != "" {
		t.Fatal(e)
	}
}

// TestOptimizedFastQuorumRecoveryDivergentState: the same, carried to the store. 0 fast-commits
// 0.0 (PUT k1 "a") with 1, 2 (Commits lost). 3 proposes 3.0 (PUT k1 "z") to 4 and 2; 2 knows 0.0,
// so 3.0 commits (slow path) with deps[0] = 0. 2 then recovers 0.0 with {2, 3, 4}. Then every
// replica is up, every instance is committed everywhere and executed: the stores must agree
// (on the fork, 0.0's recovery adds deps[3] = 0: every replica but 0 executes 3.0 first).
func TestOptimizedFastQuorumRecoveryDivergentState(t *testing.T) {
	c := newCluster(t, 5)
	optimized(c)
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
	if !c.heal(20, everyone(5)...) {
		t.Fatalf("the replicas did not commit every instance")
	}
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
	if e := c.agreementError(); e != "" {
		t.Fatal(e)
	}
}
