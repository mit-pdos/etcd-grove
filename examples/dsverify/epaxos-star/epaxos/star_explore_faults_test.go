package epaxos

// The explorer of star_explore_test.go with the fault modes of review h104
// (notes/epaxos-optimized-quorum-plan.md §8.5; notes/epaxos-star-m0-review.md, the review's test code
// TestH104Explore without its execution log, which needs instrumentation in exec.go):
//   - crash-stop of up to f replicas (XCRASH, capped at f): a crashed replica takes no step again;
//     the messages it sent before crashing may still be delivered, the ones to it are lost; heal
//     runs among the live replicas only;
//   - non-FIFO links (unless XFIFO): any pending message of a link may be delivered or lost next;
//   - a recovery weight (XREC, 20): more recoveries, at random live replicas, at any time;
//   - a race mode (TestStarExploreRace, or XRACE): 2-3 conflicting PUTs (one key) at distinct
//     coordinators, each PreAccept delivered to a random subset, some replies delivered, some
//     coordinators crashed, then the random schedule (concurrent recoveries of the same instances);
//   - not thrifty (XNOTHRIFTY): PreAccept and Accept to all.
// Every step checks agreement and Visibility; the end heals the live replicas, executes, and
// compares the stores, as exploreStar.
//
// The heal applies the lab's E5 (committed deps raise crtInstance) at each live replica before each
// round: the code does not have it (it was dropped from the series, plan §8.1), and without it a
// committed instance that depends on an instance only a crashed replica knew is never executed
// (review caveat 2, a liveness gap under crash-stop that M3 must decide). XNOE5 turns the harness's
// E5 off; a run that then leaves an instance unexecuted is counted as stuck, not as a violation.
//
// Knobs as exploreStar's (XN, XE, XRUNS, XSTEPS, XSEED, XPROP, XKEYS, XPAR, XDROPS, XNOALIVE,
// XTRACE), plus XCRASH, XFIFO, XREC, XRACE, XNOTHRIFTY, XNOE5. Defaults: crash up to f, non-FIFO,
// losses in half the runs.

import (
	"fmt"
	"math/rand"
	"os"
	"strings"
	"sync"
	"testing"

	"github.com/imdea-software/swiftpaxos-epaxos/state"
)

type faultOpts struct {
	steps    int
	drops    bool
	alive    bool
	nofifo   bool
	race     bool
	thrifty  bool
	e5       bool
	maxCrash int
	recW     int
}

func exploreFaults(n int, seed int64, o faultOpts, keepTrace bool) (res xres) {
	res.seed = seed
	res.err = "harness stopped"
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
		if !o.thrifty {
			r.Thrifty = false
		}
	}
	maxCrash := o.maxCrash
	if maxCrash > f {
		maxCrash = f
	}
	crashed := make([]bool, n)
	ncrash := 0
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
	// pick: the oldest pending message of the link (FIFO), or any of them (non-FIFO)
	pick := func(from, to int32) *tmsg {
		var ms []*tmsg
		for _, m := range c.pending {
			if m.from == from && m.to == to {
				ms = append(ms, m)
				if !o.nofifo {
					break
				}
			}
		}
		if len(ms) == 0 {
			return nil
		}
		return ms[rng.Intn(len(ms))]
	}
	crash := func(i int32) {
		crashed[i] = true
		ncrash++
		logf("crash r%d", i)
		c.drop(to(i))
	}
	res.err = ""
	if o.race {
		m := 2 + rng.Intn(2)
		if m > n {
			m = n
		}
		coords := rng.Perm(n)[:m]
		for _, q := range coords {
			c.propose(int32(q), put(1, fmt.Sprintf("r%d", q)))
			logf("propose r%d", q)
		}
		for _, mm := range c.take(kind("PreAccept")) {
			if rng.Intn(3) != 0 {
				c.deliver(mm)
				logf("deliver %s", mm)
			} else {
				logf("drop %s", mm)
			}
		}
		for _, mm := range c.take(kind("PreAcceptReply")) {
			if rng.Intn(3) == 0 {
				c.deliver(mm)
				logf("deliver %s", mm)
			}
		}
		for _, q := range coords {
			if ncrash < maxCrash && rng.Intn(2) == 0 {
				crash(int32(q))
			}
		}
		if !check() {
			return
		}
	}
	for s := 0; s < o.steps; s++ {
		c.collect()
		x := rng.Intn(100 + o.recW)
		i := int32(rng.Intn(n))
		switch {
		case x < 8 && nprop < maxProp:
			if crashed[i] {
				continue
			}
			cmds := []state.Command{randCmd()}
			if rng.Intn(5) == 0 {
				cmds = append(cmds, randCmd())
			}
			logf("propose r%d %v", i, cmdsString(cmds))
			c.propose(i, cmds...)
			nprop++
		case x < 10:
			if !crashed[i] && c.takeProposal(i) {
				logf("r%d takes a resubmitted proposal", i)
			}
		case x < 11 && ncrash < maxCrash:
			if !crashed[i] {
				crash(i)
			}
		case x < 15 && o.alive:
			j := int32(rng.Intn(n))
			if i == j {
				continue
			}
			c.r[i].Alive[j] = !c.r[i].Alive[j]
			logf("alive r%d[%d] = %v", i, j, c.r[i].Alive[j])
		case x < 19 && o.drops:
			if m := pick(i, int32(rng.Intn(n))); m != nil {
				c.remove(m)
				logf("drop %s", m)
			}
		case x >= 100 || (x >= 19 && x < 31):
			if crashed[i] {
				continue
			}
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
		default:
			to := int32(rng.Intn(n))
			m := pick(i, to)
			if m == nil {
				continue
			}
			c.remove(m)
			if crashed[to] {
				logf("lost (crashed) %s", m)
				continue
			}
			logf("deliver %s", m)
			c.deliver(m)
			for j := range crashed {
				if crashed[j] {
					c.drop(toAny(int32(j)))
				}
			}
		}
		if !check() {
			return
		}
	}

	// heal among the live replicas
	var live []int32
	for j := 0; j < n; j++ {
		if !crashed[j] {
			live = append(live, int32(j))
		}
	}
	for _, a := range live {
		for j := 0; j < n; j++ {
			if crashed[j] {
				c.r[a].Alive[j] = false
			}
		}
	}
	raise := func() bool { // the lab's E5, in the harness (see the file's comment)
		raised := false
		if !o.e5 {
			return false
		}
		for _, a := range live {
			r := c.r[a]
			for q := 0; q < n; q++ {
				for k := 0; k < testRowSize; k++ {
					if in := r.InstanceSpace[q][k]; committed(in) && in.Deps != nil {
						for qq := 0; qq < n; qq++ {
							if in.Deps[qq] > r.crtInstance[qq] {
								r.crtInstance[qq] = in.Deps[qq]
								raised = true
							}
						}
					}
				}
			}
		}
		return raised
	}
	done := false
	for round := 0; round < 30 && !done; round++ {
		c.drop(func(m *tmsg) bool { return crashed[m.to] || crashed[m.from] })
		raise()
		if !c.heal(10, live...) {
			continue
		}
		took := false
		for _, a := range live {
			for c.takeProposal(a) {
				took = true
			}
		}
		if !check() {
			return
		}
		done = !took && !raise()
	}
	if !check() {
		return
	}
	if !done {
		res.stuck = true
		return
	}
	for _, a := range live {
		c.execAll(a)
	}
	for q := int32(0); q < int32(n); q++ {
		top := int32(-1)
		for _, j := range live {
			if c.r[j].crtInstance[q] > top {
				top = c.r[j].crtInstance[q]
			}
		}
		for k := int32(0); k <= top; k++ {
			for _, a := range live {
				in := c.inst(a, q, k)
				if in == nil || in.Status != EXECUTED {
					if !o.e5 {
						res.stuck = true // caveat 2: not executed for want of E5
						return
					}
					res.err = fmt.Sprintf("r%d did not execute %d.%d: %s (live %v)", a, q, k, in2s(in), live)
					return
				}
				if a == live[0] {
					res.commits++
					if isNop(in.Cmds) {
						res.nopsDone++
					}
				}
			}
		}
	}
	for k := int64(1); k <= int64(keys); k++ {
		v0 := c.value(live[0], k)
		for _, a := range live[1:] {
			if v := c.value(a, k); v != v0 {
				res.err = fmt.Sprintf("diverged: key %d is %q at r%d, %q at r%d", k, v0, live[0], v, a)
				return
			}
		}
	}
	return
}

func runExploreFaults(t *testing.T, race bool) {
	n := xenv("XN", 3)
	runs := xenv("XRUNS", 300)
	if testing.Short() {
		runs = 50
	}
	base := int64(xenv("XSEED", 1))
	par := xenv("XPAR", 8)
	dropMode := os.Getenv("XDROPS")
	if dropMode == "" {
		dropMode = "half"
	}
	o := faultOpts{
		steps:    xenv("XSTEPS", 300),
		alive:    os.Getenv("XNOALIVE") == "",
		nofifo:   os.Getenv("XFIFO") == "",
		race:     race || os.Getenv("XRACE") != "",
		thrifty:  os.Getenv("XNOTHRIFTY") == "",
		e5:       os.Getenv("XNOE5") == "",
		maxCrash: xenv("XCRASH", (n-1)/2),
		recW:     xenv("XREC", 20),
	}
	optsFor := func(seed int64) faultOpts {
		oo := o
		oo.drops = dropMode == "1" || (dropMode == "half" && seed%2 == 0)
		return oo
	}
	var mu sync.Mutex
	var bad, stuck, commits, nopsC int
	var first *xres
	sem := make(chan bool, par)
	var wg sync.WaitGroup
	for k := 0; k < runs; k++ {
		seed := base + int64(k)
		wg.Add(1)
		sem <- true
		go func() {
			defer wg.Done()
			defer func() { <-sem }()
			r := exploreFaults(n, seed, optsFor(seed), false)
			mu.Lock()
			defer mu.Unlock()
			commits += r.commits
			nopsC += r.nopsDone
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
	t.Logf("N %d runs %d %+v drops %q: violations %d, stuck %d; %d instances committed and executed (%d Nops)",
		n, runs, o, dropMode, bad, stuck, commits, nopsC)
	if first != nil {
		r := exploreFaults(n, first.seed, optsFor(first.seed), os.Getenv("XTRACE") != "")
		t.Log(strings.Join(r.trace, "\n"))
		t.Errorf("seed %d (e %d): %s", first.seed, first.e, first.err)
	}
}

// TestStarExploreFaults: the explorer with crash-stop, non-FIFO links and more recoveries.
func TestStarExploreFaults(t *testing.T) { runExploreFaults(t, false) }

// TestStarExploreRace: the same, each run starting with a race of conflicting proposals.
func TestStarExploreRace(t *testing.T) { runExploreFaults(t, true) }
