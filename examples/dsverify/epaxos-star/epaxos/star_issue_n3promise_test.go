package epaxos

import "testing"

// N = 3: replica 1 pre-accepts 0.0, recovers it (sub-case 3: Accept at its ballot); replica 2
// recovers it with the leader's report (sub-case 5: Phase 1), its PreAccept reaches only replica 1
// (replica 0 marked dead), which answers ACCEPTED at its lower ballot: replica 2's slow path sets
// inst.bal to that lower ballot, below its own vote's.
func TestThreeReplicasSlowPathPromise(t *testing.T) {
	c := newCluster(t, 3)
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0), to(1)) // 1 pre-accepts at ballot 0
	c.drop(kind("PreAcceptReply"))
	c.recover(1, 0, 0)
	c.run(kind("Prepare"), from(1), to(2))
	c.drop(kind("Prepare"), from(1), to(0))
	c.run(kind("PrepareReply"), from(2), to(1)) // sub-case 3: 1 accepts
	t.Logf("after 1's recovery: r1 %s", instString(c.inst(1, 0, 0)))
	c.drop(kind("Accept"), from(1))
	c.recover(2, 0, 0)
	c.run(kind("Prepare"), from(2), to(0))
	c.drop(kind("Prepare"), from(2), to(1))
	c.r[2].Alive[0] = false
	c.run(kind("PrepareReply"), from(0), to(2)) // sub-case 5: Phase 1 at 2's ballot
	t.Logf("after 2's recovery: r2 %s lb.lastTried %d", instString(c.inst(2, 0, 0)), c.inst(2, 0, 0).lb.lastTriedBallot)
	t.Logf("pending: %v", c.pending)
	c.run(kind("PreAccept"), from(2), to(1))
	c.run(kind("PreAcceptReply"), from(1), to(2))
	in := c.inst(2, 0, 0)
	t.Logf("after the first reply: r2 %s lb.lastTried %d lb.ballot %d lb.status %d", instString(in), in.lb.lastTriedBallot, in.lb.ballot, in.lb.status)
	if in.bal < in.vbal || in.bal < in.lb.lastTriedBallot {
		t.Errorf("replica 2's promise went down: bal %d < vbal %d / lastTried %d", in.bal, in.vbal, in.lb.lastTriedBallot)
	}
	c.settle(among(1, 2))
	t.Logf("end: r1 %s; r2 %s", instString(c.inst(1, 0, 0)), instString(c.inst(2, 0, 0)))
	if e := c.agreementError(); e != "" {
		t.Error(e)
	}
}
