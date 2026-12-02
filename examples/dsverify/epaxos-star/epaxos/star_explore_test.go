package epaxos

// A random explorer of EPaxos* over the in-memory cluster of cluster_test.go (thrifty, as the
// deployment runs it), adapted from helper h88's and h93's explorers
// (issues/epaxos-three-replicas-slow-path-lowers-promise/explore_test.go,
// issues/epaxos-own-instance-recovery-loses-put/explore_test.go) to EPaxos*'s messages, to any N
// and to every valid fast quorum. Each run draws a fast quorum n - e among the valid ones (0 <= e
// <= f, n >= 2e+f-1; XE fixes e) and plays a random schedule:
//   - proposals of puts, gets and scans (of one key) on XKEYS keys, at random replicas, sometimes
//     two in one batch;
//   - the run loop taking a proposal a Nop commit resubmitted (committedHere);
//   - recoveries, at random replicas, of instances they know and have not committed (the
//     executor's, and the paper's recover(id), at any time: premature suspicions included);
//   - failure-detector flips (Alive), unless XNOALIVE;
//   - losses of a link's oldest message, with XDROPS (or in every other run with XDROPS=half);
//   - otherwise, deliveries of the oldest message of a random link (FIFO links, as TCP).
// After every step it checks agreement (two replicas never commit an instance with different
// commands, seq or deps) and Visibility (of two interfering commands committed anywhere, one is in
// the other's dependencies). Then, unless XNOFINISH, it heals: every replica up, every message
// delivered, every replica recovers what it has not committed and takes its resubmitted proposals,
// until every instance is committed everywhere (a run that does not get there is counted as stuck:
// liveness, not a safety violation); then every replica executes everything, and every instance
// must be executed and the stores equal (keys 1..XKEYS). Knobs (environment): XN (replicas, 3),
// XE (e; default random valid), XRUNS (runs, 300), XSTEPS (steps per run, 300), XSEED (first
// seed, 1), XPROP (most proposals per run, 6), XKEYS (keys, 2), XPAR (parallel runs, 8),
// XDROPS, XNOALIVE, XNOFINISH, XTRACE (log the first violating run's schedule).

import (
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/imdea-software/swiftpaxos-epaxos/state"
)

type xres struct {
	seed     int64
	e        int
	err      string // a safety violation
	stuck    bool   // healing did not commit everything (liveness)
	trace    []string
	nops     int // recoveries that accepted a Nop (Stats "nops")
	commits  int // instances committed and executed at the end
	nopsDone int // of them, Nops
}

func xenv(k string, d int) int {
	if v, err := strconv.Atoi(os.Getenv(k)); err == nil {
		return v
	}
	return d
}

func (c *tcluster) headOf(from, to int32) *tmsg {
	for _, m := range c.pending {
		if m.from == from && m.to == to {
			return m
		}
	}
	return nil
}

// validEs is every e valid for n and f = (n-1)/2 (Theorem 14).
func validEs(n int) []int {
	f := (n - 1) / 2
	var es []int
	for e := 0; e <= f; e++ {
		if n >= 2*e+f-1 && n >= 2*f+1 {
			es = append(es, e)
		}
	}
	return es
}

// takeProposal is the run loop taking one proposal from replica i's ProposeChan (a resubmission).
func (c *tcluster) takeProposal(i int32) bool {
	r := c.r[i]
	if len(r.ProposeChan) == 0 {
		return false
	}
	p := <-r.ProposeChan
	r.handlePropose(p)
	c.collect()
	return true
}

func exploreStar(n int, seed int64, steps int, drops, alive, finish, keepTrace bool) (res xres) {
	res.seed = seed
	res.err = "harness stopped" // replaced below unless the harness's t.Fatalf ends the run
	rng := rand.New(rand.NewSource(seed))
	c := newCluster(&testing.T{}, n)
	f := (n - 1) / 2
	es := validEs(n)
	res.e = es[rng.Intn(len(es))]
	if e := xenv("XE", -1); e >= 0 {
		res.e = e
	}
	for _, r := range c.r {
		r.configureQuorums(f, n-res.e)
	}
	logf := func(format string, a ...any) {
		if keepTrace {
			res.trace = append(res.trace, fmt.Sprintf(format, a...))
		}
	}
	defer func() {
		if p := recover(); p != nil {
			res.err = fmt.Sprintf("panic: %v", p)
		}
		for _, r := range c.r {
			res.nops += r.Stats.M["nops"]
		}
	}()
	keys := xenv("XKEYS", 2)
	maxProp := 2 + rng.Intn(xenv("XPROP", 6)-1)
	nprop := 0
	randCmd := func() state.Command {
		k := int64(1 + rng.Intn(keys))
		switch x := rng.Intn(6); {
		case x < 3:
			return put(k, fmt.Sprintf("v%d", nprop))
		case x < 5:
			return get(k)
		default:
			return scan(k, 1)
		}
	}
	check := func() bool {
		if e := c.agreementError(); e != "" {
			res.err = "agreement: " + e
			return false
		}
		if e := c.depsError(); e != "" {
			res.err = "visibility: " + e
			return false
		}
		return true
	}
	res.err = ""
	for s := 0; s < steps; s++ {
		c.collect()
		x := rng.Intn(100)
		switch {
		case x < 8 && nprop < maxProp:
			i := int32(rng.Intn(n))
			cmds := []state.Command{randCmd()}
			if rng.Intn(5) == 0 {
				cmds = append(cmds, randCmd())
			}
			logf("propose r%d %v", i, cmdsString(cmds))
			c.propose(i, cmds...)
			nprop++
		case x < 10:
			i := int32(rng.Intn(n))
			if c.takeProposal(i) {
				logf("r%d takes a resubmitted proposal", i)
			}
		case x < 22:
			i := int32(rng.Intn(n))
			q := int32(rng.Intn(n))
			top := c.r[i].crtInstance[q]
			if top < 0 {
				continue
			}
			k := int32(rng.Intn(int(top) + 1))
			if committed(c.inst(i, q, k)) {
				continue
			}
			logf("recover r%d %d.%d", i, q, k)
			c.recover(i, q, k)
		case x < 25 && alive:
			i, j := int32(rng.Intn(n)), int32(rng.Intn(n))
			if i == j {
				continue
			}
			c.r[i].Alive[j] = !c.r[i].Alive[j]
			logf("alive r%d[%d] = %v", i, j, c.r[i].Alive[j])
		case x < 29 && drops:
			from, to := int32(rng.Intn(n)), int32(rng.Intn(n))
			if m := c.headOf(from, to); m != nil {
				c.remove(m)
				logf("drop %s", m)
			}
		default:
			from, to := int32(rng.Intn(n)), int32(rng.Intn(n))
			m := c.headOf(from, to)
			if m == nil {
				continue
			}
			c.remove(m)
			logf("deliver %s", m)
			c.deliver(m)
		}
		if !check() {
			return
		}
	}
	if !finish {
		return
	}
	// heal: every replica up; deliver, recover, take resubmissions, until nothing is left
	all := everyone(n)
	done := false
	for round := 0; round < 30 && !done; round++ {
		if !c.heal(10, all...) {
			continue
		}
		took := false
		for _, i := range all {
			for c.takeProposal(i) {
				took = true
				logf("heal: r%d takes a resubmitted proposal", i)
			}
		}
		if !check() {
			return
		}
		done = !took
	}
	if !check() {
		return
	}
	if !done {
		res.stuck = true
		return
	}
	for _, i := range all {
		c.execAll(i)
	}
	for q := int32(0); q < int32(n); q++ {
		top := int32(-1)
		for _, j := range all {
			if c.r[j].crtInstance[q] > top {
				top = c.r[j].crtInstance[q]
			}
		}
		for k := int32(0); k <= top; k++ {
			for _, i := range all {
				in := c.inst(i, q, k)
				if in == nil || in.Status != EXECUTED {
					res.err = fmt.Sprintf("r%d did not execute %d.%d: %v", i, q, k, in)
					return
				}
				if i == 0 {
					res.commits++
					if isNop(in.Cmds) {
						res.nopsDone++
					}
				}
			}
		}
	}
	for k := int64(1); k <= int64(keys); k++ {
		v0 := c.value(0, k)
		for _, i := range all[1:] {
			if v := c.value(i, k); v != v0 {
				res.err = fmt.Sprintf("diverged: key %d is %q at r0, %q at r%d", k, v0, v, i)
				return
			}
		}
	}
	return
}

// TestStarExplore runs the explorer (XRUNS runs at XN replicas) and fails on any safety
// violation, logging the first one's schedule with XTRACE. Stuck runs (healing did not commit
// everything) are counted, not failed.
func TestStarExplore(t *testing.T) {
	n := xenv("XN", 3)
	runs := xenv("XRUNS", 300)
	if testing.Short() {
		runs = 50
	}
	steps := xenv("XSTEPS", 300)
	base := int64(xenv("XSEED", 1))
	par := xenv("XPAR", 8)
	dropMode := os.Getenv("XDROPS")
	alive := os.Getenv("XNOALIVE") == ""
	finish := os.Getenv("XNOFINISH") == ""
	var mu sync.Mutex
	var bad, stuck, nopRuns int
	perE := map[int]int{}
	commits, nopsCommitted := 0, 0
	var first *xres
	sem := make(chan bool, par)
	var wg sync.WaitGroup
	for i := 0; i < runs; i++ {
		seed := base + int64(i)
		drops := dropMode == "1" || (dropMode == "half" && seed%2 == 0)
		wg.Add(1)
		sem <- true
		go func() {
			defer wg.Done()
			defer func() { <-sem }()
			ch := make(chan xres, 1)
			go func() {
				var r xres
				defer func() { ch <- r }()
				r = exploreStar(n, seed, steps, drops, alive, finish, false)
			}()
			r := <-ch
			mu.Lock()
			defer mu.Unlock()
			perE[r.e]++
			commits += r.commits
			nopsCommitted += r.nopsDone
			if r.nops > 0 {
				nopRuns++
			}
			if r.stuck {
				stuck++
			}
			if r.err != "" {
				bad++
				if first == nil || r.seed < first.seed {
					rr := r
					first = &rr
				}
			}
		}()
	}
	wg.Wait()
	t.Logf("N %d runs %d (per e: %v) steps %d drops %q alive-flips %v finish %v: violations %d, stuck %d; %d instances committed and executed (%d Nops), %d runs recovered with a Nop",
		n, runs, perE, steps, dropMode, alive, finish, bad, stuck, commits, nopsCommitted, nopRuns)
	if first != nil {
		drops := dropMode == "1" || (dropMode == "half" && first.seed%2 == 0)
		r := exploreStar(n, first.seed, steps, drops, alive, finish, os.Getenv("XTRACE") != "")
		t.Logf("seed %d e %d: %s", first.seed, r.e, r.err)
		t.Log(strings.Join(r.trace, "\n"))
		t.Errorf("seed %d (e %d): %s", first.seed, first.e, first.err)
	}
}
