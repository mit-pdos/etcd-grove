package gryff

// The fast path at the configured fast quorum (notes/epaxos-optimized-quorum-plan.md §7.4's Γ3,
// §9.5): with every PreAccept reply equal to the leader's initial attributes, the leader commits
// on the fast path, at every replica count of the deployment's range (2 to 5), thrifty or not.

import (
	"fmt"
	"testing"

	"gryff/src/epaxosproto"
)

func TestStarFastPath(t *testing.T) {
	for _, thrifty := range []bool{false, true} {
		for n := 2; n <= 5; n++ {
			t.Run(fmt.Sprintf("N=%d/thrifty=%v", n, thrifty), func(t *testing.T) {
				old := testThrifty
				testThrifty = thrifty
				defer func() { testThrifty = old }()
				c := newCluster(t, n)
				c.propose(0, cas(1, 0, 7))
				c.settle(kind("PreAccept"))
				c.settle(to(0))
				if in := c.inst(0, 0, 0); in.Status != epaxosproto.COMMITTED {
					t.Fatalf("leader's instance has status %d after every PreAccept reply (fast quorum %d):\n%s",
						in.Status, c.e[0].fastPathQuorum(), c.summary())
				}
				c.finish()
			})
		}
	}
}

// TestStarResidualSeed (plan §3.3): the explorer's run at N = 5, thrifty, seed 10, which broke the
// dependency invariant on the fork with all twelve local TryPreAccept fixes.
func TestStarResidualSeed(t *testing.T) {
	old := testThrifty
	testThrifty = true
	defer func() { testThrifty = old }()
	c := explore(t, 5, 10, 300)
	c.check()
}
