package epaxos

import "testing"

// h35: with the driver's F = (N-1)/2, an even N = 4 gives F = 1, fast quorum 2F = 2 (leader + 1
// reply; Thrifty sends the PreAccept to one peer only). Two interfering puts proposed at
// replicas 0 and 2 reach disjoint fast quorums {0,1} and {2,3}: both fast-commit, neither in the
// other's deps. Fault-free. With N = 5 the same schedule does not violate the invariant.
func evenRun(t *testing.T, n int) string {
	c := newCluster(t, n)
	c.propose(0, put(1, "a"))
	c.propose(2, put(1, "b"))
	c.settle()
	t.Logf("n=%d fast=%v/%v inst00=%s inst20=%s", n, c.r[0].Stats.M["fast"], c.r[2].Stats.M["fast"],
		instString(c.inst(0, 0, 0)), instString(c.inst(2, 2, 0)))
	if e := c.agreementError(); e != "" {
		return e
	}
	if e := c.depsError(); e != "" {
		// show the execution divergence: replicas execute in their own order
		vals := ""
		for i := int32(0); i < int32(n); i++ {
			c.execAll(i)
			vals += c.value(i, 1) + " "
		}
		t.Logf("n=%d values of key 1 per replica after exec: %s", n, vals)
		return e
	}
	return ""
}

func TestH35EvenN4(t *testing.T) {
	if e := evenRun(t, 4); e != "" {
		t.Errorf("N=4: %s", e)
	}
}

func TestH35OddN5(t *testing.T) {
	if e := evenRun(t, 5); e != "" {
		t.Errorf("N=5: %s", e)
	}
}

func TestH35OddN3(t *testing.T) {
	if e := evenRun(t, 3); e != "" {
		t.Errorf("N=3: %s", e)
	}
}

func TestH35More(t *testing.T) {
	for _, n := range []int{6, 7, 8, 9, 11, 15} {
		if e := evenRun(t, n); e != "" {
			t.Errorf("N=%d: %s", n, e)
		}
	}
}
