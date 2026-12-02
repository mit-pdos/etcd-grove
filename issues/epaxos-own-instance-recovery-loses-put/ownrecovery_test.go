package epaxos

import "testing"

// The tests below run on the in-memory cluster of cluster_test.go: thrifty replicas, every link
// FIFO (a message is delivered after the earlier ones of its link), no message lost, no replica
// crashed or marked dead. The only faults are timing: a replica's executor starts a recovery of an
// instance that is still not committed after COMMIT_GRACE_PERIOD (executeCommands), here the
// replica's own instance, whose PreAccept reply is slow.

// deliverHead delivers the oldest pending message of the link from -> to, which must be of kind k.
func (c *tcluster) deliverHead(from, to int32, k string) {
	c.t.Helper()
	c.collect()
	for i, m := range c.pending {
		if m.from == from && m.to == to {
			if m.kind() != k {
				c.t.Fatalf("head of %d->%d is %s, not %s", from, to, m, k)
			}
			c.pending = append(c.pending[:i:i], c.pending[i+1:]...)
			c.deliver(m)
			return
		}
	}
	c.t.Fatalf("nothing pending on %d->%d (want %s)", from, to, k)
}

// checkStores executes everything every replica has committed, checks that every replica has
// executed instance q.k, and fails if the replicas' values of key 1 differ.
func (c *tcluster) checkStores(q, k int32) {
	c.t.Helper()
	vals := make([]string, c.n)
	for i := int32(0); i < int32(c.n); i++ {
		c.execAll(i)
		in := c.inst(i, q, k)
		if in == nil || in.Status != EXECUTED {
			c.t.Fatalf("replica %d has not executed %d.%d", i, q, k)
		}
		c.t.Logf("replica %d: %d.%d %s", i, q, k, instString(in))
		vals[i] = c.value(i, 1)
	}
	c.t.Logf("key 1 at each replica: %q", vals)
	if e := c.agreementError(); e != "" {
		c.t.Log(e)
	}
	for i := 1; i < c.n; i++ {
		if vals[i] != vals[0] {
			c.t.Fatalf("the replicas' stores diverge: key 1 is %q", vals)
		}
	}
}

// Three replicas. Replica 0 proposes put(1, "d") (instance 0.0, ballot 0; thrifty: its PreAccept
// goes to replica 1 only). The PreAccept reply is slow, and replica 0's executor recovers 0.0 twice
// (once per grace period); a replica recovering its own instance takes ballot 0 again (makeBallot).
// Replica 2 answers the first Prepare (it has no vote); then every pending message is delivered,
// oldest first. Replica 0 executes the put (and answers its client); replicas 1 and 2 commit 0.0
// with an empty command list and never apply it.
func TestThreeReplicasOwnRecoveryLosesPut(t *testing.T) {
	c := newCluster(t, 3)
	c.propose(0, put(1, "d"))
	c.recover(0, 0, 0) // the executor's recoveries of 0.0, at ballot 0
	c.recover(0, 0, 0)
	c.deliverHead(0, 2, "Prepare")
	c.settle() // every pending message and the ones they cause, oldest first
	c.checkStores(0, 0)
}

// Five replicas, the same kind of schedule: replica 2 proposes put(1, "d") (2.0, ballot 2) and
// recovers it twice at ballot 2; every pending message is delivered, oldest first; replica 0, which
// has not committed 2.0, recovers it (its executor; ballot 5), and every message is delivered.
// Replica 2 executes the put; replicas 0, 1, 3 and 4 commit 2.0 as a no-op.
func TestFiveReplicasOwnRecoveryLosesPut(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(2, put(1, "d"))
	c.recover(2, 2, 0)
	c.recover(2, 2, 0)
	c.settle()
	if !committed(c.inst(0, 2, 0)) {
		c.recover(0, 2, 0) // replica 0's executor
		c.settle()
	}
	c.checkStores(2, 0)
}
