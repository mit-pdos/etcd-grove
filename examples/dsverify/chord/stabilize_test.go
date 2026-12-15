package chord

// TestStabilizeAfterChaos asks whether go-chord's correctness, as a liveness property, holds:
// after a period of faults (calls failing as timeouts do, so live vnodes look dead; hosts crashing
// and restarting with the same vnode ids), once the faults stop, does the ring become ideal (every
// live vnode's successor list is the next live vnodes in ring order, its predecessor the previous
// one) and do lookups then return the right vnodes? It is the property of Liben-Nowell, Balakrishnan
// and Karger (PODC 2002) and Zave ("Reasoning about identifier spaces", "Making Chord correct"),
// here without Zave's stable base: any host may crash.
//
// It is an experiment, skipped unless CHORD_STAB is set. Knobs (environment):
//   CHORD_STAB_HOSTS   hosts (default 10)
//   CHORD_STAB_VNODES  vnodes per host (default 8)
//   CHORD_STAB_SUCCS   successor list length (default 8)
//   CHORD_STAB_FAIL    per-call failure probability during the chaos, in percent (default 50)
//   CHORD_STAB_CRASH   1 to crash and restart hosts during the chaos (default 1)
//   CHORD_STAB_CHAOS   chaos length in ms (default 5000)
//   CHORD_STAB_CALM    how long to wait for the ideal ring after the chaos, in ms (default 20000)
//   CHORD_STAB_RUNS    runs (default 1); CHORD_STAB_SEED the first run's seed (default 1)
//   CHORD_STAB_DUMP    set: print every live vnode's successors and predecessor when a run fails
// Each run reports whether and when the ring became ideal and lookups correct, and if not, the
// shape of the successor graph (cycles, how many times each winds around the identifier ring).

import (
	"bytes"
	"crypto/sha1"
	"fmt"
	"math/rand"
	"os"
	"sort"
	"strconv"
	"sync"
	"testing"
	"time"
)

func stabEnv(name string, def int) int {
	if s := os.Getenv(name); s != "" {
		if v, err := strconv.Atoi(s); err == nil {
			return v
		}
	}
	return def
}

// chaosTrans routes calls between hosts in this process (as MultiLocalTrans, with a lock). A call
// to a crashed host fails (Ping answers false, as BlackholeTransport); while chaos is on, any call
// fails with probability fail, as TCPTransport's calls do when they time out.
type chaosTrans struct {
	mu    sync.RWMutex
	hosts map[string]*LocalTransport
	rmu   sync.Mutex
	rng   *rand.Rand
	fail  float64 // guarded by rmu
}

func (c *chaosTrans) flake() bool {
	c.rmu.Lock()
	defer c.rmu.Unlock()
	return c.fail > 0 && c.rng.Float64() < c.fail
}

func (c *chaosTrans) setFail(f float64) {
	c.rmu.Lock()
	c.fail = f
	c.rmu.Unlock()
}

func (c *chaosTrans) host(h string) (*LocalTransport, error) {
	if c.flake() {
		return nil, fmt.Errorf("timeout")
	}
	c.mu.RLock()
	defer c.mu.RUnlock()
	if lt, ok := c.hosts[h]; ok {
		return lt, nil
	}
	return nil, fmt.Errorf("host %s down", h)
}

func (c *chaosTrans) ListVnodes(h string) ([]*Vnode, error) {
	lt, err := c.host(h)
	if err != nil {
		return nil, err
	}
	return lt.ListVnodes(h)
}

func (c *chaosTrans) Ping(v *Vnode) (bool, error) {
	if c.flake() {
		return false, fmt.Errorf("timeout")
	}
	c.mu.RLock()
	lt, ok := c.hosts[v.Host]
	c.mu.RUnlock()
	if !ok {
		return false, nil
	}
	return lt.Ping(v)
}

func (c *chaosTrans) GetPredecessor(v *Vnode) (*Vnode, error) {
	lt, err := c.host(v.Host)
	if err != nil {
		return nil, err
	}
	return lt.GetPredecessor(v)
}

func (c *chaosTrans) Notify(t, s *Vnode) ([]*Vnode, error) {
	lt, err := c.host(t.Host)
	if err != nil {
		return nil, err
	}
	return lt.Notify(t, s)
}

func (c *chaosTrans) FindSuccessors(v *Vnode, n int, k []byte) ([]*Vnode, error) {
	lt, err := c.host(v.Host)
	if err != nil {
		return nil, err
	}
	return lt.FindSuccessors(v, n, k)
}

func (c *chaosTrans) ClearPredecessor(t, s *Vnode) error {
	lt, err := c.host(t.Host)
	if err != nil {
		return err
	}
	return lt.ClearPredecessor(t, s)
}

func (c *chaosTrans) SkipSuccessor(t, s *Vnode) error {
	lt, err := c.host(t.Host)
	if err != nil {
		return err
	}
	return lt.SkipSuccessor(t, s)
}

func (c *chaosTrans) Register(v *Vnode, o VnodeRPC) {
	c.mu.Lock()
	defer c.mu.Unlock()
	lt, ok := c.hosts[v.Host]
	if !ok {
		lt = InitLocalTransport(nil).(*LocalTransport)
		c.hosts[v.Host] = lt
	}
	lt.Register(v, o)
}

func (c *chaosTrans) deregister(h string) {
	c.mu.Lock()
	delete(c.hosts, h)
	c.mu.Unlock()
}

// stabCluster is the hosts' rings, nil for a crashed host.
type stabCluster struct {
	t     *testing.T
	trans *chaosTrans
	conf  func(h string) *Config
	mu    sync.Mutex
	rings map[string]*Ring
	names []string
	// restarted: hosts (re)started after the initial ring, with the number of their vnodes that
	// Join left with no successor
	restarted map[string]int
}

func (c *stabCluster) live() []string {
	c.mu.Lock()
	defer c.mu.Unlock()
	var out []string
	for _, h := range c.names {
		if c.rings[h] != nil {
			out = append(out, h)
		}
	}
	return out
}

func (c *stabCluster) crash(h string) {
	c.mu.Lock()
	r := c.rings[h]
	c.rings[h] = nil
	c.mu.Unlock()
	if r == nil {
		return
	}
	c.trans.deregister(h) // calls to it fail from now on
	r.Shutdown()
}

// start (re)starts host h, joining through a live host; it retries while joins fail, and gives
// up (leaving h down) after a few seconds.
func (c *stabCluster) start(h string, rng *rand.Rand) bool {
	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		live := c.live()
		if len(live) == 0 {
			r, _ := Create(c.conf(h), c.trans)
			c.mu.Lock()
			c.rings[h] = r
			c.mu.Unlock()
			return true
		}
		via := live[rng.Intn(len(live))]
		r, err := Join(c.conf(h), c.trans, via)
		if err == nil {
			empty := 0
			for _, vn := range r.vnodes {
				vn.mu.Lock()
				if vn.knownSuccessors() == 0 {
					empty++
				}
				vn.mu.Unlock()
			}
			c.mu.Lock()
			c.rings[h] = r
			if c.restarted != nil {
				c.restarted[h] += empty
			}
			c.mu.Unlock()
			return true
		}
		// A failed Join may have registered its vnodes: take them away again.
		c.trans.deregister(h)
		time.Sleep(5 * time.Millisecond)
	}
	return false
}

type vsnap struct {
	vn    *localVnode
	succs []*Vnode
	pred  *Vnode
}

func (c *stabCluster) snapshot() []vsnap {
	c.mu.Lock()
	var rs []*Ring
	for _, h := range c.names {
		if r := c.rings[h]; r != nil {
			rs = append(rs, r)
		}
	}
	c.mu.Unlock()
	var out []vsnap
	for _, r := range rs {
		for _, vn := range r.vnodes {
			vn.mu.Lock()
			s := make([]*Vnode, len(vn.successors))
			copy(s, vn.successors)
			out = append(out, vsnap{vn, s, vn.predecessor})
			vn.mu.Unlock()
		}
	}
	sort.Slice(out, func(i, j int) bool { return bytes.Compare(out[i].vn.Id, out[j].vn.Id) < 0 })
	return out
}

func vid(v *Vnode) string {
	if v == nil {
		return "nil"
	}
	return fmt.Sprintf("%x", v.Id[:3])
}

// ideal reports what keeps the snapshot from the ideal ring (empty: it is ideal).
func ideal(snap []vsnap, nsucc int) []string {
	n := len(snap)
	var bad []string
	want := min(nsucc, n-1)
	for i, s := range snap {
		for j := 0; j < nsucc; j++ {
			var exp *Vnode
			if j < want {
				exp = &snap[(i+1+j)%n].vn.Vnode
			}
			got := s.succs[j]
			if (exp == nil) != (got == nil) || (exp != nil && !bytes.Equal(exp.Id, got.Id)) {
				bad = append(bad, fmt.Sprintf("%s.succ[%d]=%s want %s", vid(&s.vn.Vnode), j, vid(got), vid(exp)))
				break
			}
		}
		if n > 1 {
			exp := &snap[(i+n-1)%n].vn.Vnode
			if s.pred == nil || !bytes.Equal(s.pred.Id, exp.Id) {
				bad = append(bad, fmt.Sprintf("%s.pred=%s want %s", vid(&s.vn.Vnode), vid(s.pred), vid(exp)))
			}
		}
	}
	return bad
}

// shape describes the graph of first successors: its cycles among live vnodes, with the number of
// vnodes on each and how many times each winds around the identifier ring (1 for a ring), and the
// vnodes whose first successor is dead or nil.
func shape(snap []vsnap) string {
	idx := map[string]int{}
	for i, s := range snap {
		idx[string(s.vn.Id)] = i
	}
	next := make([]int, len(snap))
	nilSucc, deadSucc := 0, 0
	for i, s := range snap {
		next[i] = -1
		if s.succs[0] == nil {
			nilSucc++
		} else if j, ok := idx[string(s.succs[0].Id)]; ok {
			next[i] = j
		} else {
			deadSucc++
		}
	}
	onCycle := 0
	color := make([]int, len(snap)) // 0 unseen, 1 on the current path, 2 done
	var cycles []string
	for i := range snap {
		var path []int
		j := i
		for j >= 0 && color[j] == 0 {
			color[j] = 1
			path = append(path, j)
			j = next[j]
		}
		if j >= 0 && color[j] == 1 {
			// a new cycle from j
			k, length, winds := j, 0, 0
			for {
				nk := next[k]
				if nk <= k {
					winds++
				}
				length++
				k = nk
				if k == j {
					break
				}
			}
			onCycle += length
			cycles = append(cycles, fmt.Sprintf("%d vnodes winding %d", length, winds))
		}
		for _, p := range path {
			color[p] = 2
		}
	}
	return fmt.Sprintf("%d live vnodes; cycles: %v; off every cycle: %d; first successor nil: %d, dead: %d",
		len(snap), cycles, len(snap)-onCycle, nilSucc, deadSucc)
}

// lookupsOk checks, from every live host, lookups of a few keys against the snapshot's ideal ring.
func (c *stabCluster) lookupsOk(snap []vsnap, nsucc int, rng *rand.Rand) (int, int) {
	n := len(snap)
	c.mu.Lock()
	var rs []*Ring
	for _, h := range c.names {
		if r := c.rings[h]; r != nil {
			rs = append(rs, r)
		}
	}
	c.mu.Unlock()
	tried, wrong := 0, 0
	for _, r := range rs {
		for k := 0; k < 5; k++ {
			key := []byte(fmt.Sprintf("key%d", rng.Int()))
			h := sha1.Sum(key)
			first := sort.Search(n, func(i int) bool { return bytes.Compare(snap[i].vn.Id, h[:]) >= 0 }) % n
			m := min(nsucc, n)
			res, err := r.Lookup(m, key)
			tried++
			if err != nil || len(res) != m {
				wrong++
				continue
			}
			for j := 0; j < m; j++ {
				if !bytes.Equal(res[j].Id, snap[(first+j)%n].vn.Id) {
					wrong++
					break
				}
			}
		}
	}
	return tried, wrong
}

func TestStabilizeAfterChaos(t *testing.T) {
	if os.Getenv("CHORD_STAB") == "" {
		t.Skip("experiment: set CHORD_STAB=1")
	}
	hosts := stabEnv("CHORD_STAB_HOSTS", 10)
	vnodes := stabEnv("CHORD_STAB_VNODES", 8)
	nsucc := stabEnv("CHORD_STAB_SUCCS", 8)
	fail := float64(stabEnv("CHORD_STAB_FAIL", 50)) / 100
	crashOn := stabEnv("CHORD_STAB_CRASH", 1) != 0
	chaos := time.Duration(stabEnv("CHORD_STAB_CHAOS", 5000)) * time.Millisecond
	calm := time.Duration(stabEnv("CHORD_STAB_CALM", 20000)) * time.Millisecond
	runs := stabEnv("CHORD_STAB_RUNS", 1)
	seed := int64(stabEnv("CHORD_STAB_SEED", 1))
	failed := 0
	for run := 0; run < runs; run++ {
		if !stabRun(t, seed+int64(run), hosts, vnodes, nsucc, fail, crashOn, chaos, calm) {
			failed++
		}
	}
	t.Logf("SUMMARY: %d of %d runs did not stabilize", failed, runs)
	if failed > 0 {
		t.Fail()
	}
}

func stabRun(t *testing.T, seed int64, hosts, vnodes, nsucc int, fail float64, crashOn bool,
	chaos, calm time.Duration) bool {
	rng := rand.New(rand.NewSource(seed))
	trans := &chaosTrans{hosts: map[string]*LocalTransport{}, rng: rand.New(rand.NewSource(seed + 1000))}
	c := &stabCluster{t: t, trans: trans, rings: map[string]*Ring{}}
	c.conf = func(h string) *Config {
		conf := DefaultConfig(h)
		conf.NumVnodes = vnodes
		conf.NumSuccessors = nsucc
		conf.StabilizeMin = time.Millisecond
		conf.StabilizeMax = 5 * time.Millisecond
		return conf
	}
	for i := 0; i < hosts; i++ {
		h := fmt.Sprintf("s%d-h%d", seed, i)
		c.names = append(c.names, h)
		if !c.start(h, rng) {
			t.Fatalf("seed %d: host %s could not join the initial ring", seed, h)
		}
	}
	defer func() {
		for _, h := range c.names {
			c.crash(h)
		}
	}()
	// Let the initial ring settle, so the chaos starts from an ideal ring.
	time.Sleep(500 * time.Millisecond)
	if bad := ideal(c.snapshot(), nsucc); len(bad) > 0 {
		t.Logf("seed %d: initial ring not ideal yet (%d defects)", seed, len(bad))
	}

	c.mu.Lock()
	c.restarted = map[string]int{}
	c.mu.Unlock()
	// Chaos: calls fail with probability fail; hosts crash and restart.
	trans.setFail(fail)
	end := time.Now().Add(chaos)
	crashes, restarts := 0, 0
	for time.Now().Before(end) {
		if crashOn {
			h := c.names[rng.Intn(len(c.names))]
			c.mu.Lock()
			up := c.rings[h] != nil
			c.mu.Unlock()
			if up && len(c.live()) > 1 {
				c.crash(h)
				crashes++
			} else if !up && c.start(h, rng) {
				restarts++
			}
		}
		time.Sleep(time.Duration(20+rng.Intn(80)) * time.Millisecond)
	}
	trans.setFail(0)
	// Restart every crashed host, with faults off: the ideal ring has them all.
	for _, h := range c.names {
		c.mu.Lock()
		up := c.rings[h] != nil
		c.mu.Unlock()
		if !up && !c.start(h, rng) {
			t.Logf("seed %d: host %s could not rejoin after the chaos", seed, h)
		}
	}
	calmStart := time.Now()
	var lastBad []string
	var snap []vsnap
	for time.Since(calmStart) < calm {
		snap = c.snapshot()
		lastBad = ideal(snap, nsucc)
		if len(lastBad) == 0 {
			tried, wrong := c.lookupsOk(snap, nsucc, rng)
			if wrong == 0 {
				t.Logf("seed %d: ideal after %v of calm (chaos: %d crashes, %d restarts; %d hosts up; %d lookups right)",
					seed, time.Since(calmStart).Round(time.Millisecond), crashes, restarts, len(c.live()), tried)
				return true
			}
			lastBad = []string{fmt.Sprintf("ideal pointers but %d of %d lookups wrong", wrong, tried)}
		}
		time.Sleep(100 * time.Millisecond)
	}
	tried, wrong := c.lookupsOk(snap, nsucc, rng)
	show := lastBad
	if len(show) > 8 {
		show = show[:8]
	}
	nilHosts := map[string]bool{}
	for _, s := range snap {
		if s.succs[0] == nil {
			nilHosts[s.vn.Host] = true
		}
	}
	for h := range nilHosts {
		c.mu.Lock()
		e, re := c.restarted[h]
		c.mu.Unlock()
		t.Logf("seed %d: host %s has a vnode with no successor; restarted: %v, vnodes Join left with none: %d", seed, h, re, e)
	}
	if os.Getenv("CHORD_STAB_DUMP") != "" {
		for i, s := range snap {
			var ss []string
			for _, v := range s.succs {
				ss = append(ss, vid(v))
			}
			t.Logf("DUMP seed %d: %3d %s host %s pred %s succs %v", seed, i, vid(&s.vn.Vnode), s.vn.Host, vid(s.pred), ss)
		}
	}
	t.Logf("seed %d: NOT ideal after %v of calm (chaos: %d crashes, %d restarts; %d hosts up): %d defects, e.g. %v; %s; %d of %d lookups wrong",
		seed, calm, crashes, restarts, len(c.live()), len(lastBad), show, shape(snap), wrong, tried)
	return false
}
