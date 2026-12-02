package epaxos

// A random explorer over the in-memory cluster at N = 3, thrifty: FIFO links (each step delivers
// the oldest pending message of one link), random recoveries, proposals of interfering commands,
// failure-detector flips (Alive), and optionally losses of a link's head. It checks agreement on
// committed values and the dependency invariant after every step, and counts runs that reach a
// lowered promise (an uncommitted instance whose bal is below its own vbal). Needs stale_test.go
// (c.remove). Knobs (environment): XRUNS (runs, 20000), XSTEPS (steps per run, 300), XSEED (first
// seed), XFINISH (then deliver everything, recover every instance until committed, execute, and
// compare the stores), XNOALIVE (no failure-detector flips), XDROPS (losses), XWANT (report only
// violations whose description starts with it: cmds, deps, seq, diverged), XNOLOW (report only a
// violation in a run with no lowered promise).

import (
	"fmt"
	"math/rand"
	"os"
	"runtime"
	"strconv"
	"sync"
	"testing"
)

type xres struct {
	seed     int64
	lowered  bool
	stale    bool // a lowered replica later took an Accept/PreAccept/Prepare at a ballot below its vbal
	err      string
	trace    []string
	final    string
	diverged bool
}

func envInt(k string, d int) int {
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

func msgBallot(m *tmsg) int32 {
	switch x := m.msg.(type) {
	case *Prepare:
		return x.Ballot
	case *PreAccept:
		return x.Ballot
	case *Accept:
		return x.Ballot
	case *Commit:
		return x.Ballot
	case *TryPreAccept:
		return x.Ballot
	}
	return -1
}

func exploreOne(seed int64, steps int, drops, finish, keepTrace bool) (res xres) {
	res.seed = seed
	rng := rand.New(rand.NewSource(seed))
	t := &testing.T{}
	c := newCluster(t, 3)
	logf := func(f string, a ...any) {
		if keepTrace {
			res.trace = append(res.trace, fmt.Sprintf(f, a...))
		}
	}
	defer func() {
		if p := recover(); p != nil {
			res.err = fmt.Sprintf("panic: %v", p)
		}
	}()
	checkLow := func() {
		for i := 0; i < 3; i++ {
			for q := 0; q < 3; q++ {
				for k := 0; k < testRowSize; k++ {
					if in := c.r[i].InstanceSpace[q][k]; in != nil && in.Status < COMMITTED && in.bal < in.vbal {
						if !res.lowered {
							logf("  LOWERED r%d %d.%d %s", i, q, k, instString(in))
						}
						res.lowered = true
					}
				}
			}
		}
	}
	settle := func() {
		for {
			c.collect()
			if len(c.pending) == 0 {
				return
			}
			m := c.pending[0]
			c.remove(m)
			logf("heal deliver %s b%d", m, msgBallot(m))
			c.deliver(m)
			checkLow()
		}
	}
	vals := []string{"a", "b", "c", "d", "e", "f"}
	nprop := 0
	maxProp := 2 + rng.Intn(3)
	for s := 0; s < steps; s++ {
		c.collect()
		x := rng.Intn(100)
		switch {
		case x < 8 && nprop < maxProp:
			i := int32(rng.Intn(3))
			cmd := put(1, vals[nprop])
			if rng.Intn(3) == 0 {
				cmd = get(1)
			}
			logf("propose r%d %s", i, cmd.String())
			c.propose(i, cmd)
			nprop++
		case x < 20:
			i := int32(rng.Intn(3))
			q := int32(rng.Intn(3))
			top := c.r[i].crtInstance[q]
			if top < 0 {
				continue
			}
			k := int32(rng.Intn(int(top) + 1))
			in := c.inst(i, q, k)
			if committed(in) {
				continue
			}
			logf("recover r%d %d.%d", i, q, k)
			c.recover(i, q, k)
		case x < 23 && os.Getenv("XNOALIVE") == "":
			i := int32(rng.Intn(3))
			j := int32(rng.Intn(3))
			if i == j {
				continue
			}
			c.r[i].Alive[j] = !c.r[i].Alive[j]
			logf("alive r%d[%d] = %v", i, j, c.r[i].Alive[j])
		case drops && x < 26:
			f, to := int32(rng.Intn(3)), int32(rng.Intn(3))
			if m := c.headOf(f, to); m != nil {
				c.remove(m)
				logf("drop %s", m)
			}
		default:
			f, to := int32(rng.Intn(3)), int32(rng.Intn(3))
			m := c.headOf(f, to)
			if m == nil {
				continue
			}
			c.remove(m)
			dst := c.r[to]
			q, k := m.inst()
			var lowBefore bool
			if in := dst.InstanceSpace[q][k]; in != nil && in.Status < COMMITTED && in.bal < in.vbal {
				lowBefore = true
			}
			logf("deliver %s b%d", m, msgBallot(m))
			c.deliver(m)
			if lowBefore {
				if b := msgBallot(m); b >= 0 {
					in := dst.InstanceSpace[q][k]
					if b < in.vbal || in.vbal < 0 {
						res.stale = true
					}
					_ = in
				}
			}
		}
		for i := 0; i < 3; i++ {
			for q := 0; q < 3; q++ {
				for k := 0; k < testRowSize; k++ {
					if in := c.r[i].InstanceSpace[q][k]; in != nil && in.Status < COMMITTED && in.bal < in.vbal {
						if !res.lowered {
							logf("  LOWERED r%d %d.%d %s", i, q, k, instString(in))
						}
						res.lowered = true
					}
				}
			}
		}
		if e := c.agreementError(); e != "" {
			res.err = classify(c) + e
			if !finish {
				return
			}
		}
		if e := c.depsError(); e != "" {
			res.err = "deps: " + e
			if !finish {
				return
			}
		}
		if res.err != "" {
			break
		}
	}
	if finish {
		// heal: every link delivers, every failure detector says alive, recoveries until every
		// known instance is committed everywhere; then every replica executes, and the stores
		// must agree
		for i := 0; i < 3; i++ {
			for j := 0; j < 3; j++ {
				if i != j {
					c.r[i].Alive[j] = true
				}
			}
		}
		for round := 0; round < 50; round++ {
			settle()
			done := true
			for i := int32(0); i < 3; i++ {
				for q := int32(0); q < 3; q++ {
					top := int32(-1)
					for j := 0; j < 3; j++ {
						if c.r[j].crtInstance[q] > top {
							top = c.r[j].crtInstance[q]
						}
					}
					for k := int32(0); k <= top; k++ {
						if !committed(c.inst(i, q, k)) {
							done = false
							logf("heal recover r%d %d.%d", i, q, k)
							c.recover(i, q, k)
							settle()
						}
					}
				}
			}
			if done {
				break
			}
		}
		vals := make([]string, 3)
		for i := int32(0); i < 3; i++ {
			c.execAll(i)
			vals[i] = c.value(i, 1)
		}
		res.final = fmt.Sprintf("%q", vals)
		if keepTrace {
			for i := int32(0); i < 3; i++ {
				for q := int32(0); q < 3; q++ {
					for k := int32(0); k <= c.r[i].crtInstance[q]; k++ {
						if in := c.inst(i, q, k); in != nil {
							logf("END r%d %d.%d %s", i, q, k, instString(in))
						}
					}
				}
			}
		}
		all := true
		for i := int32(0); i < 3; i++ {
			for q := int32(0); q < 3; q++ {
				top := int32(-1)
				for j := 0; j < 3; j++ {
					if c.r[j].crtInstance[q] > top {
						top = c.r[j].crtInstance[q]
					}
				}
				for k := int32(0); k <= top; k++ {
					if in := c.inst(i, q, k); in == nil || in.Status != EXECUTED {
						all = false
						res.final += fmt.Sprintf(" r%d:%d.%d-unexecuted", i, q, k)
					}
				}
			}
		}
		if all && (vals[0] != vals[1] || vals[1] != vals[2]) {
			res.diverged = true
		}
		if res.err == "" {
			if e := c.agreementError(); e != "" {
				res.err = classify(c) + e
			}
		}
	}
	return
}

// classify names what differs in the first disagreement: "cmds", "deps" or "seq".
func classify(c *tcluster) string {
	for q := int32(0); q < 3; q++ {
		for k := int32(0); k < testRowSize; k++ {
			var first *Instance
			for i := 0; i < 3; i++ {
				in := c.r[i].InstanceSpace[q][k]
				if !committed(in) {
					continue
				}
				if first == nil {
					first = in
					continue
				}
				if !sameCmds(first.Cmds, in.Cmds) {
					return "cmds: "
				}
				if !equal(first.Deps, in.Deps) {
					return "deps: "
				}
				if first.Seq != in.Seq {
					return "seq: "
				}
			}
		}
	}
	return ""
}

func TestExploreN3(t *testing.T) {
	runs := envInt("XRUNS", 20000)
	steps := envInt("XSTEPS", 300)
	base := int64(envInt("XSEED", 1))
	drops := os.Getenv("XDROPS") != ""
	finish := os.Getenv("XFINISH") != ""
	want := os.Getenv("XWANT") // only count violations whose text starts with this (cmds, deps, seq, diverged)
	var mu sync.Mutex
	var lowered, stale, bad, badNoLow int
	var first *xres
	var wg sync.WaitGroup
	ch := make(chan int64)
	for w := 0; w < runtime.NumCPU(); w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for seed := range ch {
				r := exploreOne(seed, steps, drops, finish, false)
				mu.Lock()
				if r.lowered {
					lowered++
				}
				if r.stale {
					stale++
				}
				if r.diverged && r.err == "" {
					r.err = "diverged: " + r.final
				} else if r.diverged {
					r.err = "diverged " + r.final + ": " + r.err
				}
				if r.err != "" && (want == "" || len(r.err) >= len(want) && r.err[:len(want)] == want) {
					bad++
					if !r.lowered {
						badNoLow++
					}
					if (os.Getenv("XNOLOW") == "" || !r.lowered) && (first == nil || r.seed < first.seed) {
						rr := r
						first = &rr
					}
				}
				mu.Unlock()
			}
		}()
	}
	for i := 0; i < runs; i++ {
		ch <- base + int64(i)
	}
	close(ch)
	wg.Wait()
	t.Logf("runs %d lowered %d stale-after-lowered %d violations %d (without a lowered promise %d)", runs, lowered, stale, bad, badNoLow)
	if first != nil {
		r := exploreOne(first.seed, steps, drops, finish, true)
		t.Logf("final stores %s diverged %v", r.final, r.diverged)
		for _, l := range r.trace {
			t.Log(l)
		}
		t.Errorf("seed %d: %s", first.seed, r.err)
	}
}
