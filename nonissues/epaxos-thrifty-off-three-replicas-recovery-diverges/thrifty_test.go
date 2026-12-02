package epaxos

import "testing"

// n3Run: three replicas, thrifty as given. Replica 2 proposes put(1, "b") (instance 2.0) and its
// PreAccepts stay in flight; replica 0 proposes put(1, "a") (instance 0.0) and its PreAccepts reach
// replicas 1 and 2 (thrifty off) or replica 1 only (thrifty on). Replica 0 takes replica 1's reply
// and stops (its Commits are lost); replica rec recovers 0.0 among replicas 1 and 2.
func n3Run(t *testing.T, thrifty bool, rec int32) (string, string) {
	c := newCluster(t, 3)
	for _, r := range c.r {
		r.Thrifty = thrifty
	}
	c.propose(2, put(1, "b"))
	held := c.take(instOf(2, 0)) // 2.0's PreAccepts: delayed
	c.propose(0, put(1, "a"))
	c.run(kind("PreAccept"), from(0))
	c.run(kind("PreAcceptReply"), from(1), to(0))
	lead := instString(c.inst(0, 0, 0))
	if !committed(c.inst(0, 0, 0)) {
		t.Fatalf("replica 0 did not commit 0.0 on replica 1's reply: %s", lead)
	}
	c.drop(fromAny(0))
	c.drop(toAny(0))
	c.recover(rec, 0, 0)
	c.settle(among(1, 2))
	for _, m := range held {
		if m.to != 0 {
			c.deliver(m)
		}
	}
	c.settle(among(1, 2))
	t.Logf("thrifty=%v recovery at %d: replica 0 %s; replica 1 %s; replica 2 %s", thrifty, rec, lead,
		instString(c.inst(1, 0, 0)), instString(c.inst(2, 0, 0)))
	return c.agreementError(), c.depsError()
}

func TestN3ThriftyOff(t *testing.T) {
	for _, rec := range []int32{1, 2} {
		if a, d := n3Run(t, false, rec); a != "" || d != "" {
			t.Errorf("thrifty off, recovery at %d: %s %s", rec, a, d)
		}
	}
}

func TestN3ThriftyOn(t *testing.T) {
	for _, rec := range []int32{1, 2} {
		if a, d := n3Run(t, true, rec); a != "" || d != "" {
			t.Errorf("thrifty on, recovery at %d: %s %s", rec, a, d)
		}
	}
}
