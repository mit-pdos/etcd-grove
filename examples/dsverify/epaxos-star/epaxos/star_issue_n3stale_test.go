package epaxos

// issues/epaxos-three-replicas-slow-path-lowers-promise.md (stale_test.go there): at N = 3 the
// slow path of a recovery's Phase 1 lowers the promise (inst.bal = lb.ballot) and a stale Accept
// then makes two values chosen. EPaxos* has no Phase 1 above ballot 0, so the issue's schedule,
// which names each message it delivers, no longer exists as such: here the same proposals and
// recoveries, in the same order, with each step delivering the oldest message of the same link
// whatever it is (head), then every instance driven to a commit (heal). Agreement and the stores
// are checked as in the issue.

import "testing"

// (The issue's description of its schedule, which this one follows step by step:)
// N = 3, thrifty, FIFO links (every message is delivered after the earlier ones of its link), no
// message lost, no replica marked dead; the replicas recover instances as their executors do. Replica
// 1 recovers instance 2.0 at ballot 10 and its first PreAccept reply (replica 2's ACCEPTED vote at 5)
// lowers its promise to 5 (handlePreAcceptReply's slow path, inst.bal = lb.ballot); replica 0's Accept
// at ballot 6, sent before replica 0 heard of ballot 10, then overwrites replica 1's vote, and replica
// 1 commits that value (W, deps on 1.0) when its own Accept at 10 (X's dependencies, none) is acked,
// while replica 2 commits the ballot-10 value: instance 2.0 is committed with two dependency lists,
// and the replicas execute the two interfering puts in different orders.
func TestThreeReplicasStaleAcceptAfterLoweredPromise(t *testing.T) {
	c := newCluster(t, 3)
	c.propose(1, put(1, "d")) // 1.0: PreAccept 1->2 waits on its link
	c.propose(2, put(1, "c")) // 2.0 at ballot 2: PreAccept 2->0
	c.head(2, 0) // 0 pre-accepts 2.0 at 2; its reply waits (replica 2 stalls)

	// replica 2 recovers its own 2.0 at ballot 5: replica 0 reports its pre-accept at 2 (the
	// leader responded: sub-case 5), Phase 1 at 5, replica 0 pre-accepts, slow path: replica 2
	// accepts X = (put c, no deps) at 5; its Accept to 0 waits
	c.recover(2, 2, 0)
	c.head(2, 0)
	c.head(0, 2) // the ballot-2 reply: ignored
	c.head(0, 2)
	c.head(2, 0)
	c.head(0, 2)
	x2 := c.inst(2, 2, 0)
	t.Logf("r2 after its recovery at 5: %s", instString(x2))
	c.head(2, 1) // late: replica 1 promises 5

	// 1.0 (put d): replica 2 pre-accepts it after 2.0, so d depends on c; its reply waits
	c.head(1, 2)
	c.head(1, 2) // replica 1's late reply to the Prepare at 5: ignored

	// replica 0 recovers 2.0 at 6 with replica 1 (no vote): sub-case 5 for its own pre-accept at
	// 5, Phase 1 at 6, replica 1 pre-accepts, slow path: replica 0 accepts W = (put c, deps on
	// 1.0) at 6 and sends its Accept to replica 1, where it waits
	c.recover(0, 2, 0)
	c.head(0, 1)
	c.head(1, 0) // replica 0 starts Phase 1 at 6: its PreAccept (no deps on 1.0) waits
	// replica 1 fast-commits 1.0 (d) on replica 2's reply, with replica 2's attributes
	c.head(2, 1)
	t.Logf("1.0 committed: %s", instString(c.inst(1, 1, 0)))
	c.head(1, 2)
	c.head(0, 1) // replica 1 pre-accepts c at 6 with deps on 1.0, seq above d's
	c.head(1, 0)
	c.head(1, 0)
	c.head(0, 2)      // replica 2 promises 6 (its reply is ignored)
	c.head(2, 0)       // X at 5: replica 0 refuses it (promised 6)
	c.head(2, 0) // ignored

	// replica 1 recovers 2.0 at 10 with replica 2 (ACCEPTED X at 5) and its own pre-accept at 6
	// (the highest vbal): sub-case 5, Phase 1 at 10; its PreAccept goes to replica 2, whose reply
	// (ACCEPTED at 5) is the first: the slow path sets inst.bal = 5
	c.recover(1, 2, 0)
	c.head(1, 2)
	c.head(2, 1)
	c.head(1, 2)
	c.head(2, 1)
	z := c.inst(1, 2, 0)
	t.Logf("r1 after its slow path at 10: %s lb.lastTried %d", instString(z), z.lb.lastTriedBallot)

	// replica 0's Accept at 6 reaches replica 1, which takes it: 6 >= its promise 5
	c.head(0, 1)
	t.Logf("r1 after the Accept at 6: %s", instString(z))
	c.head(1, 0) // replica 0 promises 10
	c.head(1, 0)            // replica 1's AcceptReply at 6, if any: ignored, replica 0 promised 10
	// replica 1's Accept at 10 (X's attributes) reaches replica 2, whose reply makes replica 1
	// commit: its instance holds W
	c.head(1, 2)
	c.head(2, 1)
	t.Logf("r1 commits: %s", instString(c.inst(1, 2, 0)))
	c.settle() // the rest: replica 1's Commit (at a ballot below the others' promises: refused), late replies

	// replica 2 recovers 2.0 at 14: its own ACCEPTED at 10 is the highest vote it sees (replica 0
	// reports W at 6): it accepts and commits the ballot-10 value
	c.recover(2, 2, 0)
	c.settle()
	// replica 0, which refused replica 2's Commit too (sent at the chosen vote's ballot, below its
	// promise), recovers it: the first report, replica 1's, has it committed with W
	c.recover(0, 2, 0)
	c.settle()
	if !c.heal(20, everyone(3)...) {
		t.Fatalf("the replicas did not commit every instance")
	}
	for i := int32(0); i < 3; i++ {
		t.Logf("end r%d: 1.0 %s, 2.0 %s", i, instString(c.inst(i, 1, 0)), instString(c.inst(i, 2, 0)))
	}
	if e := c.agreementError(); e != "" {
		t.Error(e)
	}
	vals := make([]string, 3)
	for i := int32(0); i < 3; i++ {
		c.execAll(i)
		vals[i] = c.value(i, 1)
	}
	t.Logf("key 1 after executing everything: %q", vals)
	if vals[0] != vals[1] || vals[1] != vals[2] {
		t.Errorf("the replicas' stores diverge: key 1 is %q", vals)
	}
}
