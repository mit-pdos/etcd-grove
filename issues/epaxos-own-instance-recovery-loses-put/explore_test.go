package epaxos

// A random explorer over the in-memory cluster of cluster_test.go (thrifty; FIFO links: a step
// delivers the oldest pending message of one link; no loss), recording each schedule as a list of
// actions (proposals of puts and gets on one key, recoveries of instances the replica knows and has
// not committed, deliveries, and with XALIVE failure-detector flips), with a greedy minimizer of the
// violating schedules. A violation: two replicas committed an instance with different values (with
// XNOSEQ, different commands or dependencies), checked after every step; with XDIV, instead, after
// the schedule every link delivers, every replica recovers what it has not committed, everything is
// executed, and the replicas' stores differ. Knobs (environment): XN (replicas, 3), XRUNS (2000),
// XSTEPS (200), XSEED (1), XPROP (proposals, 4), XMIN (violations to minimize, 20), XWANT (count
// only violations whose description contains it, e.g. "diverged").

import (
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"testing"
)

type act struct {
	k    byte // 'P' propose, 'G' propose get, 'R' recover, 'A' alive flip, 'D' deliver head
	a, b int32
	c    int32
	v    string
}

func (x act) String() string {
	switch x.k {
	case 'P':
		return fmt.Sprintf("propose r%d put(1,%q)", x.a, x.v)
	case 'G':
		return fmt.Sprintf("propose r%d get(1)", x.a)
	case 'R':
		return fmt.Sprintf("recover r%d %d.%d", x.a, x.b, x.c)
	case 'A':
		return fmt.Sprintf("alive flip r%d[%d]", x.a, x.b)
	}
	return fmt.Sprintf("deliver %d->%d", x.a, x.b)
}

// replay runs the actions; it returns the index of the action after which a violation first
// shows (-1 if none), the violation, and the trace (descriptions of what was done).
func replay(n int, acts []act, trace bool) (int, string, []string) {
	t := &testing.T{}
	c := newCluster(t, n)
	var tr []string
	res := -1
	msg := ""
	func() {
		defer func() {
			if p := recover(); p != nil {
				msg = fmt.Sprintf("panic: %v", p)
			}
		}()
		for i, x := range acts {
			c.collect()
			switch x.k {
			case 'P':
				c.propose(x.a, put(1, x.v))
			case 'G':
				c.propose(x.a, get(1))
			case 'R':
				if x.c > c.r[x.a].crtInstance[x.b] || committed(c.inst(x.a, x.b, x.c)) {
					continue
				}
				c.recover(x.a, x.b, x.c)
			case 'A':
				c.r[x.a].Alive[x.b] = !c.r[x.a].Alive[x.b]
			case 'D':
				m := c.headOf(x.a, x.b)
				if m == nil {
					continue
				}
				c.removeMsg(m)
				if trace {
					tr = append(tr, fmt.Sprintf("deliver %s b%d", m, msgBallot(m)))
				}
				c.deliver(m)
			}
			if trace && x.k != 'D' {
				tr = append(tr, x.String())
			}
			if trace {
				for r := int32(0); r < int32(n); r++ {
					for q := int32(0); q < int32(n); q++ {
						for k := int32(0); k <= c.r[r].crtInstance[q] && k < testRowSize; k++ {
							if in := c.inst(r, q, k); in != nil {
								tr = append(tr, fmt.Sprintf("    r%d %d.%d %s", r, q, k, instString(in)))
							}
						}
					}
				}
			}
			if e := agreeErr(c); e != "" {
				res, msg = i, e
				return
			}
		}
		if os.Getenv("XDIV") != "" {
			if trace {
				healLog = func(l string) { tr = append(tr, l) }
				defer func() { healLog = nil }()
			}
			if d := healDiverge(c); d != "" {
				res, msg = len(acts)-1, d
				if trace {
					tr = append(tr, "heal: "+d)
					for r := int32(0); r < int32(n); r++ {
						for q := int32(0); q < int32(n); q++ {
							for k := int32(0); k <= c.r[r].crtInstance[q] && k < testRowSize; k++ {
								if in := c.inst(r, q, k); in != nil {
									tr = append(tr, fmt.Sprintf("  END r%d %d.%d %s", r, q, k, instString(in)))
								}
							}
						}
					}
				}
			}
		}
	}()
	if msg != "" && res < 0 {
		res = len(acts)
	}
	return res, msg, tr
}

func genActs(rng *rand.Rand, n, steps int, alive bool, maxProp int) []act {
	vals := []string{"a", "b", "c", "d", "e", "f"}
	var acts []act
	np := 0
	for s := 0; s < steps; s++ {
		x := rng.Intn(100)
		switch {
		case x < 8 && np < maxProp:
			i := int32(rng.Intn(n))
			if rng.Intn(3) == 0 {
				acts = append(acts, act{k: 'G', a: i})
			} else {
				acts = append(acts, act{k: 'P', a: i, v: vals[np]})
			}
			np++
		case x < 20:
			acts = append(acts, act{k: 'R', a: int32(rng.Intn(n)), b: int32(rng.Intn(n)), c: int32(rng.Intn(3))})
		case x < 23 && alive:
			i, j := int32(rng.Intn(n)), int32(rng.Intn(n))
			if i != j {
				acts = append(acts, act{k: 'A', a: i, b: j})
			}
		default:
			acts = append(acts, act{k: 'D', a: int32(rng.Intn(n)), b: int32(rng.Intn(n))})
		}
	}
	return acts
}

func minimize(n int, acts []act, want string) []act {
	ok := func(a []act) bool {
		i, m, _ := replay(n, a, false)
		return i >= 0 && !strings.HasPrefix(m, "panic") && strings.Contains(m, want)
	}
	i, _, _ := replay(n, acts, false)
	acts = append([]act(nil), acts[:i+1]...)
	for changed := true; changed; {
		changed = false
		for chunk := len(acts) / 2; chunk >= 1; chunk /= 2 {
			for j := 0; j+chunk <= len(acts); {
				try := append(append([]act(nil), acts[:j]...), acts[j+chunk:]...)
				if ok(try) {
					acts = try
					if k, _, _ := replay(n, acts, false); k+1 < len(acts) {
						acts = acts[:k+1]
					}
					changed = true
				} else {
					j++
				}
			}
		}
	}
	return acts
}

func TestExploreUpstream(t *testing.T) {
	n := envInt("XN", 3)
	runs := envInt("XRUNS", 2000)
	steps := envInt("XSTEPS", 200)
	base := int64(envInt("XSEED", 1))
	alive := os.Getenv("XALIVE") != ""
	maxProp := envInt("XPROP", 4)
	want := os.Getenv("XWANT")
	bad := 0
	var best []act
	for s := base; s < base+int64(runs); s++ {
		rng := rand.New(rand.NewSource(s))
		acts := genActs(rng, n, steps, alive, maxProp)
		i, m, _ := replay(n, acts, false)
		if i < 0 || strings.HasPrefix(m, "panic") || !strings.Contains(m, want) {
			continue
		}
		bad++
		if bad > envInt("XMIN", 20) {
			continue
		}
		mm := minimize(n, acts, want)
		if best == nil || len(mm) < len(best) {
			best = mm
			t.Logf("seed %d: %d actions", s, len(mm))
		}
	}
	t.Logf("N=%d runs %d violating %d", n, runs, bad)
	if best != nil {
		_, m, tr := replay(n, best, true)
		for _, x := range best {
			t.Logf("ACT %#v", x)
		}
		for _, l := range tr {
			t.Log(l)
		}
		t.Errorf("violation: %s", m)
	}
}

// agreeErr: agreementError, ignoring seq when XNOSEQ is set.
func agreeErr(c *tcluster) string {
	if os.Getenv("XNOSEQ") == "" {
		return c.agreementError()
	}
	for q := int32(0); q < int32(c.n); q++ {
		for k := int32(0); k < testRowSize; k++ {
			var first *Instance
			var fi int
			for i := 0; i < c.n; i++ {
				in := c.r[i].InstanceSpace[q][k]
				if !committed(in) {
					continue
				}
				if first == nil {
					first, fi = in, i
					continue
				}
				if !sameCmds(first.Cmds, in.Cmds) || !equal(first.Deps, in.Deps) {
					return fmt.Sprintf("instance %d.%d: replica %d committed %s, replica %d committed %s",
						q, k, fi, instString(first), i, instString(in))
				}
			}
		}
	}
	return ""
}

// healDiverge: every link delivers, failure detectors all alive, recoveries until every known
// instance is committed everywhere; then every replica executes; returns a description if the
// stores differ.
var healLog func(string)

func (c *tcluster) tsettle() {
	for {
		ms := c.take()
		if len(ms) == 0 {
			return
		}
		for _, m := range ms {
			if healLog != nil {
				healLog(fmt.Sprintf("heal deliver %s b%d", m, msgBallot(m)))
			}
			c.deliver(m)
		}
	}
}

func healDiverge(c *tcluster) string {
	n := c.n
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			if i != j {
				c.r[i].Alive[j] = true
			}
		}
	}
	for round := 0; round < 50; round++ {
		c.tsettle()
		done := true
		for i := int32(0); i < int32(n); i++ {
			for q := int32(0); q < int32(n); q++ {
				top := int32(-1)
				for j := 0; j < n; j++ {
					if c.r[j].crtInstance[q] > top {
						top = c.r[j].crtInstance[q]
					}
				}
				for k := int32(0); k <= top; k++ {
					if !committed(c.inst(i, q, k)) {
						done = false
						if healLog != nil {
							healLog(fmt.Sprintf("heal recover r%d %d.%d", i, q, k))
						}
						c.recover(i, q, k)
						c.tsettle()
					}
				}
			}
		}
		if done {
			break
		}
	}
	vals := make([]string, n)
	for i := int32(0); i < int32(n); i++ {
		c.execAll(i)
		vals[i] = c.value(i, 1)
	}
	for i := int32(0); i < int32(n); i++ {
		for q := int32(0); q < int32(n); q++ {
			for k := int32(0); k <= c.r[i].crtInstance[q]; k++ {
				if in := c.inst(i, q, k); in == nil || in.Status != EXECUTED {
					return ""
				}
			}
		}
	}
	for i := 1; i < n; i++ {
		if vals[i] != vals[0] {
			return fmt.Sprintf("diverged stores %q", vals)
		}
	}
	return ""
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

func (c *tcluster) removeMsg(m *tmsg) {
	for i, x := range c.pending {
		if x == m {
			c.pending = append(c.pending[:i:i], c.pending[i+1:]...)
			return
		}
	}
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
