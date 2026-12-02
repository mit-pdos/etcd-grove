package gryff

// Recovery scenarios at N = 4 and N = 5 (the replica counts at which the handler's N > 3 code
// runs: the committed-deps fast-path condition and the TryPreAccept branch of recovery), and a
// random schedule explorer. See cluster_test.go for the harness.

import (
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"testing"

	"gryff/src/gryffproto"
	"gryff/src/state"
)

// finish heals every link, delivers everything, runs every live replica's executor and delivers
// what it sends, then checks the cluster.
func (c *tcluster) finish() {
	c.heal()
	c.settle()
	for i := int32(0); i < int32(c.n); i++ {
		c.execute(i)
	}
	c.settle()
	c.check()
}

// TestGFaultFree: one CAS through replica 0, every message delivered: every replica commits and
// executes it, and the client is answered.
func TestGFaultFree(t *testing.T) {
	for _, n := range []int{4, 5} {
		c := newCluster(t, n)
		c.propose(0, cas(1, 0, 7))
		c.finish()
		for i := int32(0); i < int32(n); i++ {
			if !committed(c.inst(i, 0, 0)) {
				t.Fatalf("N = %d: replica %d did not commit 0.0", n, i)
			}
		}
		if c.replies[0].Len() == 0 {
			t.Fatalf("N = %d: no reply to the client", n)
		}
	}
}

// TestGSlowLeaderAccept (N = 5): replica 0's PreAccept reaches 1 and 2 only; 0 is cut off. Replica 1
// recovers with replies from 2 and 3: two copies equal to the leader's (count 2 = N/2) take the
// Accept branch.
func TestGSlowLeaderAccept(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), toAny(1, 2))
	c.isolate(0)
	c.recover(1, 0, 0)
	c.settle()
	if !committed(c.inst(1, 0, 0)) {
		t.Fatalf("recovery did not commit:\n%s", c.summary())
	}
	c.finish()
}

// TestGTryPreAccept: replica 0's PreAccept for a CAS reaches replica 1 only (the other links of 0
// are slow). Replica 1's executor waits for the instance past the grace period and recovers it.
// Its Prepare is answered by two replicas that never heard of the instance, so one copy (its own)
// equals the leader's: fewer than N/2, at least (N/2+1)/2 = 1, so recovery sends TryPreAccepts
// (N = 4 and N = 5; at N = 3 the count 1 = N/2 takes the Accept branch). The replicas receiving
// them must go on serving.
func TestGTryPreAccept(t *testing.T) {
	for _, n := range []int{4, 5} {
		t.Run(fmt.Sprintf("N=%d", n), func(t *testing.T) {
			c := newCluster(t, n)
			c.propose(0, cas(1, 0, 7))
			c.settle(kind("PreAccept"), to(1))
			c.isolate(0)
			c.recover(1, 0, 0)
			c.settle(kind("Prepare"), toAny(2, 3))
			c.settle(kind("PrepareReply"), fromAny(2, 3))
			// gryff-star: no TryPreAccept any more; the recovery decides
			c.finish()
			if !committed(c.inst(1, 0, 0)) {
				t.Fatalf("the recovery did not decide 0.0:\n%s", c.summary())
			}
		})
	}
}

// TestGCompetingRecoveries (N = 5): replica 0's PreAccept reaches 1 and 2; 0 is cut off; 1 and 2
// recover the instance concurrently, their Prepares interleaved.
func TestGCompetingRecoveries(t *testing.T) {
	c := newCluster(t, 5)
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), toAny(1, 2))
	c.isolate(0)
	c.recover(1, 0, 0)
	c.recover(2, 0, 0)
	c.settle(kind("Prepare"), fromAny(1), toAny(3, 4))
	c.settle(kind("Prepare"), fromAny(2), toAny(3, 4, 1))
	c.settle(kind("Prepare"), fromAny(1), toAny(2))
	c.settle()
	c.finish()
}

// explore runs one random schedule of the deployment's configuration at n replicas: CASes on two
// keys proposed at random replicas, every message delayed at random (links held and released,
// FIFO each), recoveries started where a replica's executor would start them, the executors run
// at random, and Gryff writes' overwrites landing at single replicas; then every link heals,
// recovery runs until every instance a replica knows of is committed, and the executors run.
func explore(t testing.TB, n int, seed int64, steps int) *tcluster {
	rng := rand.New(rand.NewSource(seed))
	c := newCluster(t, n)
	c.trace = os.Getenv("GRYFF_TRACE") != ""
	if e := envInt("GRYFF_E", -1); e >= 0 {
		// gryff-star: a fast quorum of n - e by hand (a sanity check of the explorer: at N = 5,
		// e = 2 breaks (B), plan §9.3)
		for i := 0; i < n; i++ {
			c.e[i].fastE = e
		}
	}
	nprop := 0
	ts := int32(1)
	act := func() {
		switch x := rng.Intn(100); {
		case x < 55:
			var heads [][2]int
			c.collect()
			for i := 0; i < n; i++ {
				for q := 0; q < n; q++ {
					if len(c.queue[i][q]) > 0 && !c.held[i][q] {
						heads = append(heads, [2]int{i, q})
					}
				}
			}
			if len(heads) > 0 {
				h := heads[rng.Intn(len(heads))]
				c.deliverHead(h[0], h[1])
			}
		case x < 65:
			if nprop < 8 {
				nprop++
				k := int64(1 + rng.Intn(2))
				old := int64(0)
				if nprop > 1 && rng.Intn(2) == 0 {
					old = int64(100 + rng.Intn(nprop-1))
				}
				c.noteInvocation(state.Key(k), state.Value(100+nprop-1))
				c.propose(int32(rng.Intn(n)), cas(k, old, int64(100+nprop-1)))
			}
		case x < 77:
			i, q := rng.Intn(n), rng.Intn(n)
			c.held[i][q] = !c.held[i][q]
		case x < 80:
			i := int32(rng.Intn(n))
			if rng.Intn(2) == 0 {
				c.isolate(i)
			} else {
				for q := 0; q < n; q++ {
					c.held[i][q], c.held[q][i] = false, false
				}
			}
		case x < 90:
			i := int32(rng.Intn(n))
			if cs := c.executorRecoveries(i); len(cs) > 0 {
				x := cs[rng.Intn(len(cs))]
				c.recover(i, x[0], x[1])
			}
		case x < 95:
			c.execute(int32(rng.Intn(n)))
		default:
			i := int32(rng.Intn(n))
			ts++
			k := state.Key(1 + rng.Intn(2))
			tag := gryffproto.Tag{Ts: ts, Cid: 50, Rmwc: 0}
			v := state.Value(1000 + ts)
			if rng.Intn(2) == 0 {
				c.logf("overwrite %d=%d %v at %d", k, v, tag, i)
				c.onReplica(i, "HandleOverwrite", func() { c.e[i].R.HandleOverwrite(k, v, &tag) })
			} else {
				// gryff-star: a write that completes, at a random majority
				for _, j := range rng.Perm(n)[:n/2+1] {
					j := int32(j)
					c.logf("overwrite %d=%d %v at %d (completing)", k, v, tag, j)
					c.onReplica(j, "HandleOverwrite", func() { c.e[j].R.HandleOverwrite(k, v, &tag) })
				}
			}
		}
	}
	crashMode := os.Getenv("GRYFF_CRASH") != ""
	crashed := 0
	for s := 0; s < steps && len(c.panics) == 0; s++ {
		if crashMode && crashed < (n-1)/2 && rng.Intn(100) < 2 {
			// gryff-star: crash-stop of a replica (at most f): what it already sent is still
			// delivered, nothing reaches it, and it never restarts; its peers' Alive flags stay set
			// (genericsmr never clears them)
			i := int32(rng.Intn(n))
			if !c.dead[i] {
				c.dead[i] = true
				crashed++
				c.logf("crash %d", i)
			}
			continue
		}
		act()
	}
	// heal, then recover until every known instance is committed everywhere alive
	c.heal()
	for round := 0; round < 20 && len(c.panics) == 0; round++ {
		c.settle()
		any := false
		for i := int32(0); i < int32(n); i++ {
			if c.dead[i] {
				continue
			}
			for _, x := range c.executorRecoveries(i) {
				any = true
				c.recover(i, x[0], x[1])
				c.settle()
			}
		}
		if !any {
			break
		}
	}
	for i := int32(0); i < int32(n); i++ {
		c.execute(i)
	}
	c.settle()
	for i := int32(0); i < int32(n); i++ {
		c.execute(i)
	}
	c.settle()
	return c
}

// stuckError: after explore's end, an instance a live replica knows of but has not committed
// (every live replica recovers what it knows; at most f replicas are dead), or "".
func (c *tcluster) stuckError() string {
	for i := int32(0); i < int32(c.n); i++ {
		if c.dead[i] {
			continue
		}
		if u := c.knownUncommitted(i); len(u) > 0 {
			return fmt.Sprintf("stuck: replica %d knows %v uncommitted after recovery", i, u)
		}
	}
	return ""
}

// executorRecoveries: the instances replica i's executor would ask to recover once their grace
// period passes: in each row, from ExecedUpTo+1 below crtInstance, the unknown (nil) ones and the
// first known one not committed (executeCommands).
func (c *tcluster) executorRecoveries(i int32) [][2]int32 {
	var out [][2]int32
	e := c.e[i]
	for q := int32(0); q < int32(c.n); q++ {
		for k := e.ExecedUpTo[q] + 1; k < e.crtInstance[q] && k < testRowSize; k++ {
			in := e.InstanceSpace[q][k]
			if in == nil {
				out = append(out, [2]int32{q, k})
				continue
			}
			if !committed(in) {
				out = append(out, [2]int32{q, k})
				break
			}
		}
	}
	return out
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil {
		return v
	}
	return def
}

// TestGExplore: GRYFF_RUNS random schedules (default 300) at N = 4 and N = 5 (GRYFF_NS: other
// counts, e.g. 3,4,5), from GRYFF_SEED; GRYFF_ALL counts every failure instead of stopping.
func TestGExplore(t *testing.T) {
	runs := envInt("GRYFF_RUNS", 300)
	base := int64(envInt("GRYFF_SEED", 1))
	steps := envInt("GRYFF_STEPS", 300)
	stopFirst := os.Getenv("GRYFF_ALL") == ""
	ns := []int{4, 5}
	if v := os.Getenv("GRYFF_NS"); v != "" {
		ns = nil
		for _, f := range strings.Split(v, ",") {
			k, _ := strconv.Atoi(f)
			ns = append(ns, k)
		}
	}
	for _, n := range ns {
		fails := map[string]int{}
		stats := map[string]int{}
		var firstSeed = map[string]int64{}
		for r := 0; r < runs; r++ {
			seed := base + int64(r)
			ct := &collectT{TB: t}
			c := explore(ct, n, seed, steps)
			for _, l := range c.log {
				for _, k := range []string{"recover ", "deliver Validate ", "deliver ValidateOK", "deliver Waiting", "deliver EAccept", "deliver ECommit", "deliver Prepare "} {
					if strings.HasPrefix(l, k) {
						stats[k]++
					}
				}
			}
			for q := 0; q < n; q++ {
				for k := 0; k < testRowSize; k++ {
					for i := 0; i < n; i++ {
						if in := c.e[i].InstanceSpace[q][k]; committed(in) {
							stats["committed instances"]++
							if len(in.Cmds) == 0 {
								stats["committed no-ops"]++
							}
							break
						}
					}
				}
			}
			for i := 0; i < n; i++ {
				stats["executions"] += len(c.execs[i])
			}
			msg := ""
			if len(c.panics) > 0 {
				msg = c.panics[0]
			} else if s := c.stuckError(); s != "" {
				msg = s
			} else {
				for _, f := range []func() string{c.agreementError, c.depsError, c.execError, c.baseError} {
					if s := f(); s != "" {
						msg = s
						break
					}
				}
			}
			if msg == "" {
				continue
			}
			key := classify(msg)
			if fails[key] == 0 {
				firstSeed[key] = seed
			}
			fails[key]++
			if stopFirst {
				t.Fatalf("N = %d, seed %d: %s\nschedule:\n  %s", n, seed, msg, joinLog(c.log))
			}
		}
		for k, v := range fails {
			t.Errorf("N = %d: %d of %d runs: %s (first seed %d)", n, v, runs, k, firstSeed[k])
		}
		t.Logf("N = %d: %d runs; totals: %v", n, runs, stats)
	}
}

type collectT struct{ testing.TB }

func (c *collectT) Fatalf(format string, args ...interface{}) { panic(fmt.Sprintf(format, args...)) }

func joinLog(l []string) string {
	s := ""
	for _, x := range l {
		s += x + "\n  "
	}
	return s
}

// classify: a failure's class, for counting (the panic's site or the check that failed).
func classify(msg string) string {
	for _, p := range []string{"interface conversion", "index out of range", "nil pointer", "stuck: ", "base: ", "instance ", "interfering", "key "} {
		if i := indexOf(msg, p); i >= 0 {
			if p == "base: " || p == "stuck: " {
				return p[:len(p)-2]
			}
			if j := indexOf(msg, "(at "); j >= 0 && p != "instance " && p != "interfering" && p != "key " {
				return msg[i:i+len(p)] + " " + msg[j:]
			}
			if p == "instance " || p == "interfering" || p == "key " {
				return map[string]string{"instance ": "agreement", "interfering": "dependency", "key ": "execution"}[p]
			}
			end := i + 60
			if end > len(msg) {
				end = len(msg)
			}
			return msg[i:end]
		}
	}
	return msg
}

func indexOf(s, sub string) int {
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return i
		}
	}
	return -1
}

// TestGSeed replays one schedule of the explorer (GRYFF_N, GRYFF_SEED, GRYFF_STEPS) and reports it.
func TestGSeed(t *testing.T) {
	if os.Getenv("GRYFF_N") == "" {
		t.Skip("GRYFF_N unset")
	}
	c := explore(t, envInt("GRYFF_N", 5), int64(envInt("GRYFF_SEED", 1)), envInt("GRYFF_STEPS", 300))
	t.Logf("final state:\n%s\nexecuted: %v", c.summary(), c.execs)
	c.check()
}

// TestGTryPreAcceptRecordsConflicts (N = 5): a command A committed by a recovery's TryPreAccept
// round, then an interfering command B committed by replicas that took part only in that round.
// Replica 0 proposes A = CAS on key 1; its PreAccept reaches replica 1 only. Replica 2 recovers A:
// replica 1 (A's copy, as the leader proposed it) and replica 3 (nothing) answer its Prepare, so
// recovery tries to pre-accept replica 1's copy: replica 2 pre-accepts it itself and replica 1
// answers the TryPreAccept, so A is accepted and committed. Replica 3 then proposes B = CAS on key 1
// with replicas 2 and 4: one of A and B must have the other in its dependencies.
func TestGTryPreAcceptRecordsConflicts(t *testing.T) {
	c := newCluster(t, 5)
	c.verbose = os.Getenv("GRYFF_VERBOSE") != ""
	c.trace = c.verbose
	c.propose(0, cas(1, 0, 7))
	c.settle(kind("PreAccept"), to(1))
	c.isolate(0)
	c.recover(2, 0, 0)
	c.settle(kind("Prepare"), toAny(1, 3))
	c.settle(kind("PrepareReply"), fromAny(1, 3))
	c.settle(kind("TryPreAccept"), toAny(1, 3))
	c.settle(kind("TryPreAcceptReply"))
	c.settle(kind("EAccept"), toAny(1, 3))
	c.settle(kind("AcceptReply"))
	if !committed(c.inst(2, 0, 0)) {
		t.Fatalf("A not committed by the recovery:\n%s", c.summary())
	}
	c.drop(fromAny(2), toAny(4)) // the rest of the recovery's messages to 4 are lost (broken connection)
	c.propose(3, cas(1, 7, 8))
	c.settle(kind("PreAccept"), from(3), toAny(2, 4))
	c.settle(to(3))
	c.settle(kind("ECommit"), from(3))
	c.execute(4) // replica 4 executes B; it never heard of A
	c.heal()
	c.settle()
	for i := int32(0); i < 4; i++ {
		c.execute(i) // replicas 0-3 execute A, then B (B does not wait for A, nor A for B)
	}
	c.settle()
	if s := c.execError(); s != "" {
		t.Logf("divergent execution: %s", s)
	}
	c.check()
}

// TestGThriftyFastPathOlderBase (N = 4, thrifty: the fast quorum F + (F+1)/2 = 3, the leader and
// two replies). Replica 1 has seen a newer Gryff write of key 1 than replica 0. Replica 3 proposes a
// CAS on key 1, pre-accepted by 0 (with its older base) and 1 (with the newer one). Replica 2
// knows a CAS of its own on key 1 (2.0) that nobody else knows. Replica 0 recovers 3.0 with 1 and 2:
// the two copies differ (in their base), so no fast commit is presumed and phase 1 runs again, adding
// 2.0 to the dependencies. The leader then receives 0's reply: its base is older than the merged one,
// which handlePreAcceptReply counts as equal, so the leader commits on the fast path with replies
// that were not identical, and 3.0 is committed with two values.
func TestGThriftyFastPathOlderBase(t *testing.T) {
	old := testThrifty
	testThrifty = true
	defer func() { testThrifty = old }()
	c := newCluster(t, 4)
	k := int64(1)
	t3, t4 := gryffproto.Tag{Ts: 3, Cid: 50}, gryffproto.Tag{Ts: 4, Cid: 50}
	c.onReplica(0, "HandleOverwrite", func() { c.e[0].R.HandleOverwrite(state.Key(k), state.Value(1003), &t3) })
	c.onReplica(1, "HandleOverwrite", func() { c.e[1].R.HandleOverwrite(state.Key(k), state.Value(1004), &t4) })
	c.propose(2, cas(k, 0, 5))
	c.drop(from(2))
	c.propose(3, cas(k, 0, 7))
	c.settle(kind("PreAccept"), from(3), toAny(0, 1))
	c.drop(kind("PreAccept"), from(3))
	c.settle(kind("PreAcceptReply"), from(1), to(3))
	c.recover(0, 3, 0)
	c.settle(kind("Prepare"), from(0), toAny(1, 2))
	c.drop(kind("Prepare"), from(0))
	c.settle(fromAny(0, 1, 2), toAny(0, 1, 2))
	c.settle(kind("PreAcceptReply"), from(0), to(3))
	t.Logf("\n%s", c.summary())
	if e := c.agreementError(); e != "" {
		t.Fatal(e)
	}
}
