package epaxos

import (
	"fmt"
	"testing"
)

// Four replicas, as the launcher builds them (run.go: f = (4-1)/2 = 1; thrifty): the fast quorum
// is FastQuorumSize() = 2 replicas, the leader and the one peer thrifty sends its PreAccept to.
// Two puts on one key, proposed at replicas 0 and 2, reach the disjoint fast quorums {0,1} and
// {2,3}: both commit on the fast path and neither depends on the other. Replicas 1 and 3 each
// execute their own leader's put first, then the other one once its commit arrives: they end
// with different values. No message is lost and no replica fails; only the delivery order is
// chosen. With three or five replicas the same schedule keeps the replicas consistent.
func interferingPuts(t *testing.T, n int) error {
	c := newCluster(t, n)
	c.propose(0, put(1, "a"))
	c.propose(2, put(1, "b"))
	// replica 0's messages reach replica 1 first, replica 2's reach replica 3 first
	c.settle(among(0, 1))
	c.settle(among(2, 3))
	for i := int32(0); i < int32(n); i++ {
		c.execAll(i)
	}
	// then every other message is delivered
	c.settle()
	vals := make([]string, n)
	for i := int32(0); i < int32(n); i++ {
		c.execAll(i)
		vals[i] = c.value(i, 1)
	}
	t.Logf("n=%d: %s and %s; key 1 at each replica: %q", n,
		instString(c.inst(0, 0, 0)), instString(c.inst(2, 2, 0)), vals)
	if e := c.agreementError(); e != "" {
		return fmt.Errorf("%s", e)
	}
	for i := 1; i < n; i++ {
		if vals[i] != vals[0] {
			return fmt.Errorf("replicas executed the two puts in different orders: key 1 is %q at replica 0 and %q at replica %d (%s)",
				vals[0], vals[i], i, c.depsError())
		}
	}
	return nil
}

func TestEvenReplicasInterferingPuts(t *testing.T) {
	if err := interferingPuts(t, 4); err != nil {
		t.Errorf("4 replicas: %v", err)
	}
}

func TestOddReplicasInterferingPuts(t *testing.T) {
	for _, n := range []int{3, 5} {
		if err := interferingPuts(t, n); err != nil {
			t.Errorf("%d replicas: %v", n, err)
		}
	}
}
