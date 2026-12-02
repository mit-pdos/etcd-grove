package gryff

// The two runs of notes/epaxos-optimized-quorum-plan.md §9.3 at N = 5 with thrifty replicas (Gryff's
// NSDI'20 configuration: fast quorum F + (F+1)/2 = 3), replayed deterministically with the harness of
// ../gryff-epaxos-trypreaccept-crash (run.sh overlays this file too). Replicas 0..4 are the plan's
// p1..p5; one key, initially (0, t0); the RMW r = CAS(0 -> 2) at replica 0.
//
//   (i)  a write w' = (1001, t1) is under way: it reached replicas 3 and 4 only. r's PreAccept reaches
//        1 and 2 (thrifty sends it to N/2 = 2 peers), both at t0: replica 0 commits r on the fast path
//        with base (0, t0).
//   (ii) a write w = (1001, t1) completed at replicas 2, 3, 4 before r. r's PreAccept reaches 1 (equal)
//        and 2 (newer base): replica 0 takes the slow path.
//
// In both, replicas 0 and 2 then crash (their unsent messages lost) and replica 1, the only survivor
// that knows of r, recovers it, as its executor does after the commit grace period, again and again.
// The survivors' states are identical in the two runs. TestGFiveThriftyRecoveryStalls requires the
// recovery to decide r, and a new RMW at replica 3 to commit, with three of five replicas up: on
// upstream neither happens, in either run. Thrifty bcastPrepare sends the Prepare to the N/2 = 2 next
// replicas by id (1 -> 2, 3) and thrifty bcastPreAccept to the first N/2 = 2 preferred peers (3 -> 4,
// 0), skipping only those not Alive, and no replica ever clears a peer's Alive flag: each round gets one
// reply of the N/2 = 2 it waits for, forever. TestGFiveThriftyOneCrash: the same with replica 0 alone
// crashed, for an RMW at replica 3. TestGFiveThriftyRecoveryAliveAware (logs only, never fails) shows
// the path the §9.3 recovery would take if the Prepare reached 3 and 4 (the survivors' Alive flags for
// 0 and 2 cleared by the test, which upstream never does): the TryPreAccept branch.
//
//	GRYFF_THRIFTY=1 RUN=TestGFiveThrifty ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v
//	FIXES=F1,F2,F3 GRYFF_THRIFTY=1 RUN=TestGFiveThriftyRecoveryAliveAware ../gryff-epaxos-trypreaccept-crash/run.sh upstream GRYFF_CHECKOUT -v

import (
	"fmt"
	"testing"

	"gryff/src/gryffproto"
	"gryff/src/state"
)

const n5Key = state.Key(1)

// n5Run builds run (i) (fast = true) or (ii) up to the crashes of replicas 0 and 2.
func n5Run(t *testing.T, fast bool) *tcluster {
	c := newCluster(t, 5)
	c.verbose = testing.Verbose()
	t1 := gryffproto.Tag{Ts: 1, Cid: 50}
	writers := []int32{3, 4} // (i): w' under way, at 3 and 4 only
	if !fast {
		writers = []int32{2, 3, 4} // (ii): w completed at a majority before r
	}
	for _, i := range writers {
		i := i
		c.logf("overwrite %d=1001 %v at %d", n5Key, t1, i)
		c.onReplica(i, "HandleOverwrite", func() { c.e[i].R.HandleOverwrite(n5Key, 1001, &t1) })
	}
	c.propose(0, cas(int64(n5Key), 0, 2))
	if k := c.count(kind("PreAccept"), from(0)); k != 2 || c.count(kind("PreAccept"), from(0), toAny(1, 2)) != 2 {
		t.Fatalf("thrifty PreAccept: want 2 messages to 1 and 2, got %d:\n%s", k, c.summary())
	}
	c.settle(kind("PreAccept"), from(0))
	c.settle(from(1), to(0)) // 1's reply first (equal), then 2's
	c.settle(from(2), to(0))
	r := c.inst(0, 0, 0)
	if fast {
		if !committed(r) || r.Base.T != (gryffproto.Tag{}) {
			t.Fatalf("run (i): replica 0 did not commit r on the fast path with base t0:\n%s", c.summary())
		}
		c.logf("run (i): replica 0 committed r on the fast path: %s", instString(r))
	} else {
		if committed(r) {
			t.Fatalf("run (ii): replica 0 committed r on the fast path:\n%s", c.summary())
		}
		c.logf("run (ii): replica 0 took the slow path: %s", instString(r))
	}
	for _, i := range []int32{0, 2} {
		c.drop(from(i))
		c.dead[i] = true
		c.logf("crash %d", i)
	}
	c.collect()
	return c
}

// survivors: the state of replicas 1, 3, 4 (instances, and the key's value and tag).
func (c *tcluster) n5Survivors() string {
	s := ""
	for _, i := range []int32{1, 3, 4} {
		m := c.e[i].R.GetStoreMetadata(n5Key)
		s += fmt.Sprintf("replica %d: key %d = (%d, %v);", i, n5Key, c.e[i].R.GetCurrentValue(n5Key), *m.Tag)
		for q := 0; q < c.n; q++ {
			for k := 0; k < testRowSize; k++ {
				if in := c.e[i].InstanceSpace[q][k]; in != nil {
					s += fmt.Sprintf(" %d.%d%s", q, k, instString(in))
				}
			}
		}
		s += "\n"
	}
	return s
}

func requireThrifty(t *testing.T) {
	if !testThrifty {
		t.Skip("GRYFF_THRIFTY unset (these runs are of thrifty replicas)")
	}
}

// TestGFiveThriftyRecoveryStalls: in both runs the survivors cannot be told apart, and replica 1's
// recovery of r (10 attempts, as its executor makes one per commit grace period, every message
// delivered) must decide r: three of five replicas are up. Then a new RMW proposed at replica 3 must
// commit too. On upstream neither happens: the recovery never gets past its Prepare (no TryPreAccept,
// no Accept is ever sent), and the new RMW's PreAccept reaches one live replica.
func TestGFiveThriftyRecoveryStalls(t *testing.T) {
	requireThrifty(t)
	states := map[bool]string{}
	for _, fast := range []bool{true, false} {
		name := map[bool]string{true: "i-fast-commit", false: "ii-completed-write"}[fast]
		t.Run(name, func(t *testing.T) {
			c := n5Run(t, fast)
			states[fast] = c.n5Survivors()
			tpas, accs, preps := 0, 0, 0
			for a := 0; a < 10; a++ {
				c.recover(1, 0, 0)
				preps += c.count(kind("Prepare"), from(1))
				tpas += c.count(kind("TryPreAccept"))
				accs += c.count(kind("EAccept"), from(1))
				c.settle()
			}
			c.check()
			t.Logf("10 recoveries of r at replica 1: %d Prepares reached a live replica, %d TryPreAccepts, %d Accepts sent", preps, tpas, accs)
			c.propose(3, cas(int64(n5Key), 1001, 3))
			c.settle()
			for a := 0; a < 10; a++ {
				c.recover(3, 3, 0)
				c.settle()
			}
			c.check()
			stuck := ""
			for _, x := range [][2]int32{{0, 0}, {3, 0}} {
				ok := false
				for _, i := range []int32{1, 3, 4} {
					ok = ok || committed(c.inst(i, x[0], x[1]))
				}
				if !ok {
					stuck += fmt.Sprintf(" %d.%d", x[0], x[1])
				}
			}
			if stuck != "" {
				t.Fatalf("replicas 1, 3, 4 are up, every message delivered, 10 recoveries each: instances%s committed at none of them:\n%s", stuck, c.n5Survivors())
			}
		})
	}
	if states[true] != states[false] {
		t.Logf("the survivors differ between the runs:\n(i)\n%s(ii)\n%s", states[true], states[false])
	} else {
		t.Logf("the survivors' states after the crashes are the same in both runs:\n%s", states[true])
	}
}

// TestGFiveThriftyRecoveryAliveAware: as above, but the survivors' Alive flags for the crashed
// replicas are cleared (which upstream never does), so replica 1's thrifty Prepare goes to 3 and 4.
// Both reply that they know nothing of r; replica 1's own copy is the only pre-accepted one
// (preAcceptCount 1 < N/2, >= (N/2+1)/2, leader not answered): recovery takes the TryPreAccept branch
// with its own copy, base t0, and sends it to 3 and 4, whose store is at t1. The test reports how
// each run ends (a panic, r committed with some base, or no decision).
func TestGFiveThriftyRecoveryAliveAware(t *testing.T) {
	requireThrifty(t)
	for _, fast := range []bool{true, false} {
		name := map[bool]string{true: "i-fast-commit", false: "ii-completed-write"}[fast]
		t.Run(name, func(t *testing.T) {
			c := n5Run(t, fast)
			for _, i := range []int32{1, 3, 4} {
				c.e[i].R.Alive[0], c.e[i].R.Alive[2] = false, false
			}
			for a := 0; a < 3 && len(c.panics) == 0; a++ {
				c.recover(1, 0, 0)
				c.settle()
			}
			for _, i := range []int32{1, 3, 4} {
				c.execute(i)
			}
			c.settle()
			t.Logf("schedule:\n  %s", joinLog(c.log))
			t.Logf("panics: %v", c.panics)
			t.Logf("survivors:\n%s", c.n5Survivors())
			t.Logf("executed: %v", c.execs)
		})
	}
}

// TestGFiveThriftyOneCrash: the same with one crash. Replica 0 crashes before anything happens;
// replica 3 proposes an RMW and recovers it 10 times, every message delivered. Its thrifty PreAccept
// and Prepare go to its two preferred peers, 4 and 0: one reply, never the N/2 = 2 it waits for.
func TestGFiveThriftyOneCrash(t *testing.T) {
	requireThrifty(t)
	c := newCluster(t, 5)
	c.verbose = testing.Verbose()
	c.dead[0] = true
	c.logf("crash 0")
	c.propose(3, cas(int64(n5Key), 0, 3))
	c.settle()
	for a := 0; a < 10; a++ {
		c.recover(3, 3, 0)
		c.settle()
	}
	c.check()
	for _, i := range []int32{1, 2, 3, 4} {
		if committed(c.inst(i, 3, 0)) {
			return
		}
	}
	t.Fatalf("replicas 1-4 are up, every message delivered, 10 recoveries: 3.0 committed at none of them:\n%s", c.summary())
}
