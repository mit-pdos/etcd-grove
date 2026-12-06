package leasetiming

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"go.uber.org/zap"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// The fault test (etcd-grove#90 S4; issues/etcd-lease-revoke-stale-leader.md, etcd-io/etcd#22714):
// the workload against a cluster whose leader stalls. Each member is a process of its own (this
// test binary, re-run with memberEnv set; its etcd log, at info, in the directory the test prints),
// so that the test can stop one (SIGSTOP). In cycles, the test moves the leadership to member 0,
// waits, stops member 0 for faultPause (longer than every TTL, so that every lease is expired on
// its clock when it resumes; the other two elect a leader meanwhile and the caches keep renewing
// through it), and resumes it. The cache and writer machines are clients of members 1 and 2 only.
//
// Sizes only (the driver's logic is the workload's): faultKeys keys, so that many leases are owned
// at once, by one cache (with many caches, most acquisitions fail and leave leases to expire, which
// fill the stale leader's revocation queue ahead of the owned ones: 40 caches gave no early removal
// in 25 cycles); TTLs of 1-2 s; idle waits of at most faultMaxWait, so that owners
// renew about every second (S4's reproduction renews 40 leases every second). Each round's history
// is checked by RunSized (porcupine, per key).
//
// Instrumentation (test only): the cache machines are served here through CacheOp, and after each
// operation the test copies the cache's entries; a watch of the ownership keys (through members 1
// and 2, with their previous values) reports every deletion of an ownership key whose lease a cache
// still held, with its deadline not yet passed on the cache's clock when the deletion was seen: an
// early removal, which correct etcd never makes (assertion 2's property). Per cycle the test logs
// the ownership-key deletions and the early removals, and for each early removal whether a writer's
// write of that key applied, and whether that cache served a cached read of it, before the deadline.
//
// On etcd with the stale-leader window the workload should panic (assertion 1 or 2); on a fixed
// etcd it passes and reports no early removal. Slow (minutes): run with LT_FAULT=1.

// memberEnv names the environment variable that makes this test binary a member: its value is the
// member's server.Config, as JSON; memberLogEnv names its log file.
const (
	memberEnv    = "LT_MEMBER"
	memberLogEnv = "LT_MEMBER_LOG"
)

const (
	faultKeys     = 40
	faultWriters  = 4
	faultMaxWait  = int64(10 * time.Millisecond)
	faultSettle   = 4 * time.Second // after the leadership moves, before the stop; after the resume
	faultBudget   = 25 * time.Minute
)

// The fault schedule and the sizes that vary between runs, from the environment (defaults: the
// short schedule). LT_FAULT_TTL and LT_FAULT_PAUSE=5,8 are S4's reproduction's (TTL 5 s, an 8 s
// stop: issues/etcd-lease-revoke-stale-leader/).
var (
	faultCaches = envInt("LT_FAULT_CACHES", 1)
	faultMaxTTL = int64(envInt("LT_FAULT_TTL", 2))
	faultPause  = time.Duration(envInt("LT_FAULT_PAUSE", 3)) * time.Second
	faultCycles = envInt("LT_FAULT_CYCLES", 25) // stop after this many cycles
	// operations per machine per round: a round must span several cycles, or the keys a stale
	// revocation hits may belong to a round whose operations have ended (S4 sizes: 20000)
	faultRoundOps = envInt("LT_FAULT_OPS", 1500)
)

// envInt is the environment variable name's integer value, or def.
func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v > 0 {
		return v
	}
	return def
}

func TestMain(m *testing.M) {
	if js := os.Getenv(memberEnv); js != "" {
		var c server.Config
		if err := json.Unmarshal([]byte(js), &c); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
		lg := zap.NewNop()
		if p := os.Getenv(memberLogEnv); p != "" {
			cfg := zap.NewProductionConfig()
			cfg.OutputPaths = []string{p}
			cfg.ErrorOutputPaths = []string{p}
			cfg.Sampling = nil
			cfg.Level = zap.NewAtomicLevelAt(zap.WarnLevel)
			if l, err := cfg.Build(); err == nil {
				lg = l
			}
		}
		server.MainLogger(c, lg)
		select {}
	}
	os.Exit(m.Run())
}

// startProcs starts a fresh cluster of k members, each a process of its own (killed when the test
// process dies) logging to dir, and returns the processes and the members' client endpoints.
func startProcs(t *testing.T, k int, dir string) ([]*exec.Cmd, []string) {
	var ps []*exec.Cmd
	var eps []string
	for i, c := range clusterConfigs(t, k) {
		js, err := json.Marshal(c)
		if err != nil {
			t.Fatal(err)
		}
		p := exec.Command(os.Args[0], "-test.run=^$")
		p.Env = append(os.Environ(), memberEnv+"="+string(js),
			memberLogEnv+"="+filepath.Join(dir, fmt.Sprintf("member%d.log", i)))
		p.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
		if err := p.Start(); err != nil {
			t.Fatal(err)
		}
		ps = append(ps, p)
		eps = append(eps, c.Client)
	}
	t.Cleanup(func() {
		for _, p := range ps {
			p.Process.Signal(syscall.SIGCONT)
			p.Process.Kill()
			p.Wait()
		}
	})
	return ps, eps
}

// status is the member at ep's id and its leader's.
func status(ep string) (uint64, uint64, bool) {
	cli, err := etcdstart.NewClients([]string{ep}, zap.NewNop())
	if err != nil {
		return 0, 0, false
	}
	defer cli.Close()
	c, cancel := ctx()
	defer cancel()
	s, err := cli.Status(c, ep)
	if err != nil {
		return 0, 0, false
	}
	return s.Header.MemberId, s.Leader, true
}

// makeLeader moves the leadership to the member at eps[0], waiting for it.
func makeLeader(t *testing.T, eps []string) bool {
	for i := 0; i < 60; i++ {
		id0, lead, ok := status(eps[0])
		if ok && lead == id0 {
			return true
		}
		for _, ep := range eps[1:] {
			id, l, ok := status(ep)
			if !ok || l != id {
				continue
			}
			cli, err := etcdstart.NewClients([]string{ep}, zap.NewNop())
			if err != nil {
				continue
			}
			c, cancel := ctx()
			_, err = cli.MoveLeader(c, id0)
			cancel()
			cli.Close()
			if err != nil {
				t.Logf("MoveLeader: %v", err)
			}
		}
		time.Sleep(500 * time.Millisecond)
	}
	return false
}

// observer is the test's view of the caches and of the writes (all on this process's clock).
type observer struct {
	mu      sync.Mutex
	caches  []map[string]entry // each cache's entries after its latest operation
	cycle   int                // the current cycle (-1 before the first stop)
	dels    map[int]int        // ownership-key deletions per cycle
	early   []early
	writes  map[string][]time.Time    // writers' applied writes per key
	cached  map[string][]cachedRead   // cached reads per key
}

type early struct {
	cycle    int
	key      string
	cache    int
	seen     time.Time
	deadline time.Time
}

type cachedRead struct {
	cache int
	at    time.Time
}

func newObserver(caches int) *observer {
	o := &observer{caches: make([]map[string]entry, caches), cycle: -1, dels: map[int]int{},
		writes: map[string][]time.Time{}, cached: map[string][]cachedRead{}}
	for i := range o.caches {
		o.caches[i] = map[string]entry{}
	}
	return o
}

// cacheOp is CacheOp with the cache's entries copied after it.
func (o *observer) cacheOp(c int) func(any, any) any {
	return func(sys any, in any) any {
		if x := in.(Input); x.Kind == KRelease {
			// Release drops ownership before it revokes: so does the copy, before the Revoke.
			o.mu.Lock()
			if e, ok := o.caches[c][x.Key]; ok {
				e.owned = false
				o.caches[c][x.Key] = e
			}
			o.mu.Unlock()
		}
		out := CacheOp(sys, in)
		now := time.Now()
		cs := sys.(*cache)
		snap := map[string]entry{}
		for k, e := range cs.ents {
			snap[k] = *e
		}
		o.mu.Lock()
		o.caches[c] = snap
		if r := out.(Output); r.Ev == EvCached {
			k := in.(Input).Key
			o.cached[k] = append(o.cached[k], cachedRead{c, now})
		}
		o.mu.Unlock()
		return out
	}
}

// writerOp is WriterOp with its applied writes recorded.
func (o *observer) writerOp(sys any, in any) any {
	out := WriterOp(sys, in)
	if out.(Output).Ev == EvApplied {
		now := time.Now()
		k := in.(Input).Key
		o.mu.Lock()
		o.writes[k] = append(o.writes[k], now)
		o.mu.Unlock()
	}
	return out
}

// watch reports the ownership keys' deletions until c is done.
func (o *observer) watch(c context.Context, cli *clientv3.Client) {
	for resp := range cli.Watch(c, Prefix, clientv3.WithPrefix(), clientv3.WithPrevKV()) {
		now := time.Now()
		for _, ev := range resp.Events {
			if ev.Type != clientv3.EventTypeDelete || !strings.HasSuffix(string(ev.Kv.Key), "/own") ||
				ev.PrevKv == nil {
				continue
			}
			key := strings.TrimSuffix(string(ev.Kv.Key), "/own")
			l := clientv3.LeaseID(ev.PrevKv.Lease)
			o.mu.Lock()
			o.dels[o.cycle]++
			for ci, ents := range o.caches {
				e, ok := ents[key]
				if ok && e.owned && e.lease == l && now.Before(e.deadline) {
					o.early = append(o.early, early{o.cycle, key, ci, now, e.deadline})
				}
			}
			o.mu.Unlock()
		}
	}
}

// explain says, for an early removal, whether a writer's write of its key applied, and whether its
// cache served a cached read of the key after it, before the deadline.
func (o *observer) explain(e early) string {
	o.mu.Lock()
	defer o.mu.Unlock()
	var firstWrite time.Time
	for _, w := range o.writes[e.key] {
		if w.After(e.seen.Add(-time.Second)) && w.Before(e.deadline) &&
			(firstWrite.IsZero() || w.Before(firstWrite)) {
			firstWrite = w
		}
	}
	reads := 0
	for _, r := range o.cached[e.key] {
		if r.cache == e.cache && r.at.After(e.seen) && r.at.Before(e.deadline) {
			reads++
		}
	}
	w := "no writer's write applied before the deadline"
	if !firstWrite.IsZero() {
		w = fmt.Sprintf("a writer's write applied %v after the deletion was seen",
			firstWrite.Sub(e.seen).Round(time.Millisecond))
	}
	return fmt.Sprintf("cycle %d: %s/own of cache %d deleted %v before its deadline; %s; %d cached reads of it by that cache after the deletion, before the deadline",
		e.cycle, e.key, e.cache, e.deadline.Sub(e.seen).Round(time.Millisecond), w, reads)
}

func TestFaultStaleLeader(t *testing.T) {
	if os.Getenv("LT_FAULT") == "" {
		t.Skip("slow fault test: set LT_FAULT=1")
	}
	dir, err := os.MkdirTemp("", "lt-fault-")
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("member logs in %s; %d caches, %d writers, %d keys, TTL ≤ %d s, %v stops", dir, faultCaches,
		faultWriters, faultKeys, faultMaxTTL, faultPause)
	ps, eps := startProcs(t, testMembers, dir)
	awaitLeader(t, eps)
	if !makeLeader(t, eps) {
		t.Fatal("member 0 never became the leader")
	}
	reps := eps[1:]

	o := newObserver(faultCaches)
	nodes := freeAddrs(t, faultCaches+faultWriters)
	for c, a := range nodes {
		cli, err := etcdstart.NewClients(Rotate(reps, c), zap.NewNop())
		if err != nil {
			t.Fatal(err)
		}
		if c < faultCaches {
			sys := &cache{cli: cli, ents: make(map[string]*entry)}
			go remote.ServeClient(c, a, func(int) any { return sys }, o.cacheOp(c), Codec(), Attempt(faultMaxTTL))
		} else {
			go remote.ServeClient(c, a, func(int) any { return cli }, o.writerOp, Codec(), Attempt(faultMaxTTL))
		}
	}
	wcli, err := etcdstart.NewClients(reps, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	wctx, wcancel := context.WithCancel(context.Background())
	defer wcancel()
	go o.watch(wctx, wcli)
	time.Sleep(time.Second) // the machines listen (the harness's wait, not the program's)

	// The cycles, concurrent with the rounds.
	stop := make(chan bool)
	cyclesDone := make(chan int)
	go func() {
		n := 0
		defer func() { cyclesDone <- n }()
		for ; n < faultCycles; n++ {
			if !makeLeader(t, eps) {
				t.Logf("cycle %d: member 0 did not become the leader", n)
			}
			select {
			case <-stop:
				return
			case <-time.After(faultSettle):
			}
			o.mu.Lock()
			o.cycle = n
			before := len(o.early)
			o.mu.Unlock()
			ps[0].Process.Signal(syscall.SIGSTOP)
			time.Sleep(faultPause)
			ps[0].Process.Signal(syscall.SIGCONT)
			time.Sleep(faultSettle)
			o.mu.Lock()
			t.Logf("cycle %d: %d ownership-key deletions, %d early removals", n, o.dels[n], len(o.early)-before)
			o.mu.Unlock()
		}
	}()

	start := time.Now()
	cycles := -1
	for r := 0; cycles < 0 && time.Since(start) < faultBudget; r++ {
		rs := time.Now()
		h := RunSized(fmt.Sprintf("%sf%d/", Prefix, r), faultKeys, faultMaxWait, nodes, faultCaches,
			faultRoundOps, faultMaxTTL)
		t.Logf("round %d (%v), linearizable: %s", r, time.Since(rs).Round(time.Second), Tally(h, faultCaches))
		select {
		case cycles = <-cyclesDone:
		default:
		}
	}
	if cycles < 0 {
		close(stop)
		cycles = <-cyclesDone
	}
	o.mu.Lock()
	es := append([]early(nil), o.early...)
	o.mu.Unlock()
	shown := 0
	for _, e := range es {
		if shown < 30 {
			t.Log(o.explain(e))
			shown++
		}
	}
	t.Logf("%d cycles, %d early removals; the workload did not fail", cycles, len(es))
}
