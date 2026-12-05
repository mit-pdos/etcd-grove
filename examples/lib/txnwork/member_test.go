package txnwork

// The workload against etcd: the requests Gen makes that trigger the KV bugs of issues/ (counted
// over Gen's inputs, TestGenTriggers), and a run of the workload against one in-process member at
// the fork's pin, checked by porcupine (TestMember), which counts the outcomes. TestMember is also
// the mutation test (mutate.sh): against a copy of the fork with a bug's fix reverted, the run must
// fail (porcupine Illegal, or the member panics).

import (
	"fmt"
	"math/rand"
	"os"
	"sort"
	"sync"
	"testing"
	"time"

	"github.com/anishathalye/porcupine"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/walarea"
)

// branches is every branch of an input's transaction, nested ones' included, and the nested
// transactions its operations reference, with their depth (1 below the top).
func branches(in Input) ([][]TOp, []tx, []int) {
	var out [][]TOp
	var subs []tx
	var depths []int
	var walk func(t tx, d int)
	walk = func(t tx, d int) {
		for _, ops := range [][]TOp{t.then, t.els} {
			out = append(out, ops)
			for _, op := range ops {
				if op.Kind == TTxn {
					s := nodeTx(in, t.idx, op.Sub)
					subs = append(subs, s)
					depths = append(depths, d+1)
					walk(s, d+1)
				}
			}
		}
	}
	if in.Kind == KTxn {
		walk(topTx(in), 0)
	}
	return out, subs, depths
}

// triggers is the names of the bug triggers (and other requests) the input holds.
func triggers(in Input) []string {
	var tr []string
	add := func(s string) { tr = append(tr, s) }
	rangeOpt := func(o ROpt) {
		if effOrder(o) != OrderNone {
			add("range sorted")
		}
		if o.Target == SortCreate {
			add("range sorted by create revision")
		}
		if o.Limit > 0 {
			add("range with a limit")
		}
		if o.Limit > 0 && effOrder(o) != OrderNone && !sortNoneLimit(o) {
			add("range sorted with a limit")
		}
		if o.KeysOnly {
			add("range keys only")
		}
	}
	del := func(end string) {
		if end == FromKey {
			add("delete from a key")
		} else if end != "" {
			add("delete of a range")
		}
	}
	switch in.Kind {
	case KRange:
		add("range (top)")
		rangeOpt(in.Opt)
	case KDel:
		del(in.End)
	case KPut:
		if in.Ign&IgnValue != 0 {
			add("put IgnoreValue")
		}
		if in.Ign&IgnLease != 0 {
			add("put IgnoreLease")
		}
	case KTxn:
		t := topTx(in)
		if tooManyOps(in, t, MaxTxnOps) {
			add("txn refused: too many ops")
			return tr
		}
		add("txn within --max-txn-ops")
		_, ok1 := branchOk(in, t.idx, t.then)
		_, ok2 := branchOk(in, t.idx, t.els)
		if !ok1 || !ok2 {
			add("txn refused: duplicate key")
		} else {
			add("txn run (no duplicate key)")
			if txWrites(in, t) {
				add("txn run with writes")
			}
			if len(in.Subs) > 0 {
				add("txn run with nested txns")
			}
		}
		bs, subs, depths := branches(in)
		for i, s := range subs {
			add("nested txn")
			if depths[i] >= 3 {
				add("nested txn, depth 3 or more")
			}
			if len(s.then)+len(s.els) == 0 {
				add("nested compare-only txn")
			}
		}
		for _, ops := range bs {
			nested := 0
			for i, op := range ops {
				switch op.Kind {
				case TTxn:
					nested++
				case TRange:
					add("range (txn)")
					rangeOpt(op.Opt)
				case TDel:
					del(op.End)
				case TPut:
					if op.Ign&IgnValue != 0 {
						add("put IgnoreValue (txn)")
					}
					if op.Ign&IgnLease != 0 {
						add("put IgnoreLease (txn)")
					}
				}
				for _, p := range ops[:i] {
					if p.Kind == TDel && op.Kind == TPut && inRange(op.Key, p.Key, p.End) {
						add("txn delete then put of a key")
						if p.End == FromKey && op.Ign != 0 {
							add("txn delete from a key then flagged put (delete-then-ignore-put)")
						}
					}
					if p.Kind == TPut && op.Kind == TPut && p.Key == op.Key {
						add("txn put then put of a key")
					}
				}
			}
			if nested > 1 {
				add("sibling nested txns")
			}
		}
	}
	return tr
}

// countTriggers counts, over n inputs of gen, the inputs holding each trigger.
func countTriggers(n int, gen func() Input) (map[string]int, map[int]int) {
	counts := map[string]int{}
	kinds := map[int]int{}
	for i := 0; i < n; i++ {
		in := gen()
		kinds[in.Kind]++
		seen := map[string]bool{}
		for _, s := range triggers(in) {
			if !seen[s] {
				counts[s]++
				seen[s] = true
			}
		}
	}
	return counts, kinds
}

func logCounts(t *testing.T, counts map[string]int, n int) {
	var names []string
	for s := range counts {
		names = append(names, s)
	}
	sort.Strings(names)
	for _, s := range names {
		t.Logf("%7d (%6.3f%%) %s", counts[s], 100*float64(counts[s])/float64(n), s)
	}
}

// smallSizes are the tests' smaller sizes: 8 keys, 4 values, up to 4 operations per branch, 2
// comparisons, numbers up to 8 (so that transactions within --max-txn-ops writing no key twice,
// which run, are common).
func smallSizes() Sizes {
	return Sizes{Keys: 8, Vals: 4, Ops: 4, Cmps: 2, Num: 8}
}

// envSizes is $TXNWORK_SIZES: "small" (smallSizes), else Full.
func envSizes() Sizes {
	if os.Getenv("TXNWORK_SIZES") == "small" {
		return smallSizes()
	}
	return Full()
}

// genTriggers counts, over n inputs drawn with the sizes sz, the inputs holding each trigger; it
// counts how often the exclusion (liveBugShape) draws again, and checks that genFrom never returns
// an excluded shape. The triggers in want must occur.
func genTriggers(t *testing.T, name string, sz Sizes, n int, want []string) {
	rng := rand.New(rand.NewSource(3))
	pick := func(m uint64) uint64 { return rng.Uint64() % m }
	excluded := 0
	raw := 0
	gen := func() Input {
		for {
			in := genAny(pick, sz)
			raw++
			if !liveBugShape(in) {
				return in
			}
			excluded++
		}
	}
	t0 := time.Now()
	counts, kinds := countTriggers(n, gen)
	t.Logf("%s sizes %+v: %d inputs in %v (%d drawn again by liveBugShape)", name, sz, n,
		time.Since(t0).Round(time.Millisecond), excluded)
	logCounts(t, counts, n)
	t.Logf("kinds: get %d, list %d, range %d, put %d, del %d, txn %d", kinds[KGet], kinds[KList],
		kinds[KRange], kinds[KPut], kinds[KDel], kinds[KTxn])
	for _, s := range want {
		if counts[s] == 0 {
			t.Errorf("%s: never generated: %s", name, s)
		}
	}
	rng2 := rand.New(rand.NewSource(4))
	for i := 0; i < n/10; i++ {
		if in := genFrom(rng2.Uint64, sz); liveBugShape(in) {
			t.Fatalf("genFrom returned an excluded input: %+v", in)
		}
	}
}

// TestGenTriggers counts, over Gen's inputs (Full sizes) and over the small sizes', the requests
// that trigger the KV bugs (and other requests); each must occur (at the Full sizes, the
// transactions that run are too rare to require).
func TestGenTriggers(t *testing.T) {
	n := envInt(t, "TXNWORK_GEN", 20000)
	common := []string{"delete from a key", "delete of a range", "put IgnoreValue",
		"put IgnoreLease", "put IgnoreValue (txn)", "txn refused: too many ops",
		"txn refused: duplicate key", "txn delete then put of a key",
		"txn delete from a key then flagged put (delete-then-ignore-put)", "nested txn",
		"nested txn, depth 3 or more", "nested compare-only txn", "sibling nested txns",
		"range sorted", "range with a limit", "range sorted with a limit", "range keys only",
		"range sorted by create revision", "range (top)", "range (txn)"}
	genTriggers(t, "full", Full(), n, common)
	small := []string{"txn run (no duplicate key)", "txn run with writes", "txn run with nested txns",
		"txn put then put of a key"}
	for _, s := range common {
		if s != "txn refused: too many ops" { // never at 4 operations a branch
			small = append(small, s)
		}
	}
	genTriggers(t, "small", smallSizes(), n, small)
}

// memberRun runs clients workers of ops operations each (Gen, Apply) against the client address
// cl, and returns the history with its real call and return times.
func memberRun(t *testing.T, cl string, clients int, ops int, gen func(int) any) []porcupine.Operation {
	t.Helper()
	cli, err := etcdstart.NewClient(cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	t0 := time.Now()
	var mu sync.Mutex
	var hist []porcupine.Operation
	var wg sync.WaitGroup
	for c := 0; c < clients; c++ {
		wg.Add(1)
		go func(c int) {
			defer wg.Done()
			for i := 0; i < ops; i++ {
				in := gen(c)
				call := time.Since(t0).Nanoseconds()
				out := Apply(cli, in)
				ret := time.Since(t0).Nanoseconds()
				mu.Lock()
				hist = append(hist, porcupine.Operation{ClientId: c, Input: in, Call: call, Output: out, Return: ret})
				mu.Unlock()
			}
		}(c)
	}
	wg.Wait()
	return hist
}

// envInt is the environment variable name as an int, or def.
func envInt(t *testing.T, name string, def int) int {
	if s := os.Getenv(name); s != "" {
		if _, err := fmt.Sscan(s, &def); err != nil {
			t.Fatal(err)
		}
	}
	return def
}

// startMember starts one in-process member in a fresh data directory, stopped when the test ends:
// its client address.
func startMember(t *testing.T, pfx string) string {
	name := fmt.Sprintf("%s%d", pfx, os.Getpid()%100000)
	walarea.Reset(t, name)
	t.Chdir(t.TempDir())
	base := 23000 + 10*rand.Intn(1000)
	peer, cl := fmt.Sprintf("127.0.0.1:%d", base), fmt.Sprintf("127.0.0.1:%d", base+1)
	s, err := etcdstart.StartServer(name, peer, cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(s.Stop)
	if err := etcdstart.Serve(s, cl); err != nil {
		t.Fatal(err)
	}
	return cl
}

// TestMember runs the workload against one in-process member ($TXNWORK_CLIENTS clients, default 4,
// of $TXNWORK_OPS operations each, default 300, drawn with the sizes $TXNWORK_SIZES: envSizes) and
// checks porcupine accepts the history; it logs
// how many requests had each outcome. Against a fork with a bug's fix reverted (mutate.sh) it must
// fail.
func TestMember(t *testing.T) {
	cl := startMember(t, "txnwork")
	t1 := time.Now()
	sz := envSizes()
	t.Logf("sizes %+v", sz)
	hist := memberRun(t, cl, envInt(t, "TXNWORK_CLIENTS", 4), envInt(t, "TXNWORK_OPS", 300), GenSized(sz))
	run := time.Since(t1)

	counts := map[string]int{}
	keys := 0
	for _, op := range hist {
		in := op.Input.(Input)
		out := op.Output.(Output)
		switch {
		case out.Err:
			counts["failed (unknown outcome)"]++
		case out.Fail == FKeyNotFound:
			counts[fmt.Sprintf("refused: key not found (kind %d)", in.Kind)]++
		case out.Fail == FDupKey:
			counts["refused: duplicate key"]++
		case out.Fail == FTooManyOps:
			counts["refused: too many ops"]++
		default:
			if in.Kind == KList && len(out.KVs) > keys {
				keys = len(out.KVs)
			}
			if in.Kind == KRange && out.More {
				counts["range with More"]++
			}
			if in.Kind == KDel && in.End != "" && out.N > 1 {
				counts["ranged delete of several keys"]++
			}
			if in.Kind == KPut && in.Ign != 0 {
				counts["flagged put applied"]++
			}
			if in.Kind == KTxn {
				counts["txn run"]++
				if isWrite(in) {
					counts["txn run with writes"]++
				}
			}
			for _, r := range out.Res {
				if r.Kind == TTxn {
					counts["nested txn run"]++
				}
				if r.Kind == TRange && r.More {
					counts["txn range with More"]++
				}
			}
		}
	}
	logCounts(t, counts, len(hist))
	t.Logf("most keys a list saw: %d", keys)
	t2 := time.Now()
	r := porcupine.CheckOperationsTimeout(Model(), hist, 10*time.Minute)
	t.Logf("%d operations in %v; porcupine: %v in %v", len(hist), run.Round(time.Millisecond), r,
		time.Since(t2).Round(time.Millisecond))
	if r != porcupine.Ok {
		t.Fatalf("porcupine: %v", r)
	}
}

// TestExcludedTriggers sends, at the pin, each trigger liveBugShape excludes because its bug is
// live there, after the writes that set it up, one at a time through Call, and checks that
// porcupine rejects the history: the workload would fail on it. When the fork pin includes the
// fixes (#84 work item), liveBugShape goes and these cases become positive checks (the history
// must be legal). (issues/etcd-txn-empty-serializable needs a member behind the others, as its own
// test sets up: not here.)
func TestExcludedTriggers(t *testing.T) {
	cl := startMember(t, "txnexcl")
	cli, err := etcdstart.NewClient(cl, zap.NewNop())
	if err != nil {
		t.Fatal(err)
	}
	defer cli.Close()
	run := func(name string, ins ...Input) {
		var hist []porcupine.Operation
		for i, in := range ins {
			out := Call(cli, in).(Output)
			if i == len(ins)-1 {
				if !liveBugShape(in) {
					t.Errorf("%s: liveBugShape does not exclude the trigger", name)
				}
				t.Logf("%s: the trigger answered rev %d, fail %d, ok %v, %d results, key-values %+v",
					name, out.Rev, out.Fail, out.Ok, len(out.Res), out.KVs)
			}
			hist = append(hist, porcupine.Operation{ClientId: 0, Input: in, Call: int64(2 * i), Output: out,
				Return: int64(2*i + 1)})
		}
		if porcupine.CheckOperations(Model(), hist) {
			t.Errorf("%s: the history is legal (fixed at the pin? then drop liveBugShape)", name)
		}
	}
	wipe := Input{Kind: KDel, Key: listFrom, End: FromKey}
	k0, k1, k2 := keyName(0), keyName(1), keyName(2)
	// issues/etcd-txn-check-intervals-sibling: a put of k1 in a nested transaction and a delete of k1
	// in a later sibling one; etcd runs both, the model refuses it (FDupKey)
	run("sibling", wipe, Input{Kind: KPut, Key: k1, Val: "a"},
		Input{Kind: KTxn, Then: []TOp{{Kind: TTxn, Sub: 0}, {Kind: TTxn, Sub: 1}},
			Subs: []Node{{Then: []TOp{{Kind: TPut, Key: k1, Val: "b"}}},
				{Then: []TOp{{Kind: TDel, Key: k1}}}}})
	// issues/etcd-range-sort-none-limit: versions k0 3, k1 2, k2 1; the range sorted by version with
	// no order and limit 1 is k2 (ascending), etcd answers k1 (the first two keys sorted)
	put := func(k string) Input { return Input{Kind: KPut, Key: k, Val: "a"} }
	run("sort-none-limit", wipe, put(k0), put(k0), put(k0), put(k1), put(k1), put(k2),
		Input{Kind: KRange, Key: listFrom, End: listTo,
			Opt: ROpt{Target: SortVersion, Order: OrderNone, Limit: 1}})
}
