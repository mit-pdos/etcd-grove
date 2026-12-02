package epaxos

// Schedule helpers of the EPaxos* tests (from issues/epaxos-three-replicas-slow-path-lowers-promise,
// stale_test.go) and heal, which drives every instance to a commit once the faults are over.

import "testing"

// next delivers the oldest pending message of the link from -> to, which must be of kind k (the
// links are FIFO, as the deployment's TCP connections: a test never delivers a message before an
// earlier one on its link).
func (c *tcluster) next(from, to int32, k string) {
	c.t.Helper()
	c.collect()
	for _, m := range c.pending {
		if m.from == from && m.to == to {
			if m.kind() != k {
				c.t.Fatalf("head of %d->%d is %s, not %s", from, to, m, k)
			}
			c.remove(m)
			c.deliver(m)
			return
		}
	}
	c.t.Fatalf("nothing pending on %d->%d (want %s)", from, to, k)
}

// head delivers the oldest pending message of the link from -> to, if there is one.
func (c *tcluster) head(from, to int32) {
	c.collect()
	for _, m := range c.pending {
		if m.from == from && m.to == to {
			c.remove(m)
			c.deliver(m)
			return
		}
	}
}

func (c *tcluster) remove(m *tmsg) {
	for i, x := range c.pending {
		if x == m {
			c.pending = append(c.pending[:i:i], c.pending[i+1:]...)
			return
		}
	}
}


// heal ends a schedule's faults among the replicas live: they all see each other alive, every
// message among them is delivered, and each recovers, one at a time, every instance it has not
// committed (up to the highest any of them knows), until all of them have committed every such
// instance (at most rounds rounds). It returns whether they did.
func (c *tcluster) heal(rounds int, live ...int32) bool {
	for _, i := range live {
		for _, j := range live {
			if i != j {
				c.r[i].Alive[j] = true
			}
		}
	}
	for round := 0; round < rounds; round++ {
		c.settle(among(live...))
		done := true
		for q := int32(0); q < int32(c.n); q++ {
			top := int32(-1)
			for _, j := range live {
				if c.r[j].crtInstance[q] > top {
					top = c.r[j].crtInstance[q]
				}
			}
			for k := int32(0); k <= top; k++ {
				for _, i := range live {
					if !committed(c.inst(i, q, k)) {
						done = false
						c.recover(i, q, k)
						c.settle(among(live...))
					}
				}
			}
		}
		if done {
			return true
		}
	}
	return false
}

// everyone is the list 0 .. n-1.
func everyone(n int) []int32 {
	var is []int32
	for i := 0; i < n; i++ {
		is = append(is, int32(i))
	}
	return is
}

var _ = testing.Verbose
