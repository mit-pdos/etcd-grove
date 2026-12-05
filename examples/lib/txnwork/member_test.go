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
// transactions its operations reference.
func branches(in Input) ([][]TOp, []tx) {
	var out [][]TOp
	var subs []tx
	var walk func(t tx)
	walk = func(t tx) {
		for _, ops := range [][]TOp{t.then, t.els} {
			out = append(out, ops)
			for _, op := range ops {
				if op.Kind == TTxn {
					s := nodeTx(in, t.idx, op.Sub)
					subs = append(subs, s)
					walk(s)
				}
			}
		}
	}
	if in.Kind == KTxn {
		walk(topTx(in))
	}
	return out, subs
}

// triggers is the names of the bug triggers (and other new requests) the input holds.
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
		if o.Limit > 0 && effOrder(o) != OrderNone {
			add("range sorted with a limit")
		}
		if o.KeysOnly {
			add("range keys only")
		}
		if o.Order == OrderNone && o.Target != SortKey && o.Limit > 0 {
			add("EXCLUDED sort-none-limit")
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
		if len(t.then)+len(t.els) == 0 {
			add("EXCLUDED compare-only txn (top)")
		}
		_, ok1 := branchOk(in, t.idx, t.then)
		_, ok2 := branchOk(in, t.idx, t.els)
		if !ok1 || !ok2 {
			add("txn writing a key twice (refused)")
		}
		bs, subs := branches(in)
		for _, s := range subs {
			add("nested txn")
			if s.idx == 1 {
				add("nested txn, depth 3")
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
				add("EXCLUDED sibling nested txns")
			}
		}
	}
	return tr
}

// TestGenTriggers counts, over Gen's inputs, the requests that trigger the KV bugs (and the other
// new requests); each must occur, and the triggers of bugs live at the pin (EXCLUDED) never.
func TestGenTriggers(t *testing.T) {
	rng := rand.New(rand.NewSource(3))
	const n = 200000
	counts := map[string]int{}
	kinds := map[int]int{}
	for i := 0; i < n; i++ {
		in := genFrom(rng.Uint64)
		kinds[in.Kind]++
		seen := map[string]bool{}
		for _, s := range triggers(in) {
			if !seen[s] {
				counts[s]++
				seen[s] = true
			}
		}
	}
	var names []string
	for s := range counts {
		names = append(names, s)
	}
	sort.Strings(names)
	for _, s := range names {
		t.Logf("%7d (%.2f%%) %s", counts[s], 100*float64(counts[s])/n, s)
	}
	t.Logf("kinds: get %d, list %d, put %d, del %d, txn %d, range %d", kinds[KGet], kinds[KList],
		kinds[KPut], kinds[KDel], kinds[KTxn], kinds[KRange])
	for _, s := range []string{"delete from a key", "delete of a range", "put IgnoreValue",
		"put IgnoreLease", "put IgnoreValue (txn)", "txn writing a key twice (refused)",
		"txn delete then put of a key", "txn put then put of a key",
		"txn delete from a key then flagged put (delete-then-ignore-put)", "nested txn",
		"nested txn, depth 3", "nested compare-only txn", "range sorted", "range with a limit",
		"range sorted with a limit", "range keys only", "range sorted by create revision",
		"range (top)", "range (txn)"} {
		if counts[s] == 0 {
			t.Errorf("never generated: %s", s)
		}
	}
	for _, s := range names {
		if len(s) > 8 && s[:8] == "EXCLUDED" {
			t.Errorf("generated %d times: %s", counts[s], s)
		}
	}
}

// memberRun runs clients workers of ops operations each (Gen, Apply) against the client address
// cl, and returns the history with its real call and return times.
func memberRun(t *testing.T, cl string, clients int, ops int) []porcupine.Operation {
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
				in := Gen(c)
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
// of $TXNWORK_OPS operations each, default 300) and checks porcupine accepts the history; it logs
// how many requests had each outcome. Against a fork with a bug's fix reverted (mutate.sh) it must
// fail.
func TestMember(t *testing.T) {
	cl := startMember(t, "txnwork")
	t1 := time.Now()
	hist := memberRun(t, cl, envInt(t, "TXNWORK_CLIENTS", 4), envInt(t, "TXNWORK_OPS", 300))
	run := time.Since(t1)

	counts := map[string]int{}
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
		default:
			if in.Kind == KRange && out.More {
				counts["range with More"]++
			}
			if in.Kind == KDel && in.End != "" && out.N > 1 {
				counts["ranged delete of several keys"]++
			}
			if in.Kind == KPut && in.Ign != 0 {
				counts["flagged put applied"]++
			}
			for _, r := range resOf(out) {
				if r.Kind == TTxn {
					counts["nested txn run"]++
				}
				if r.Kind == TRange && r.More {
					counts["txn range with More"]++
				}
			}
		}
	}
	var names []string
	for s := range counts {
		names = append(names, s)
	}
	sort.Strings(names)
	for _, s := range names {
		t.Logf("%6d %s", counts[s], s)
	}
	t2 := time.Now()
	r := porcupine.CheckOperationsTimeout(Model(), hist, 10*time.Minute)
	t.Logf("%d operations in %v; porcupine: %v in %v", len(hist), run.Round(time.Millisecond), r,
		time.Since(t2).Round(time.Millisecond))
	if r != porcupine.Ok {
		t.Fatalf("porcupine: %v", r)
	}
}

// TestExcludedTriggers sends, at the pin, each trigger Gen leaves out because its bug is live
// there, after the writes that set it up, one at a time through Call, and checks that porcupine
// rejects the history: the extended workload would fail on it. When the fork fixes one, its case
// fails here, and Gen may generate it. (issues/etcd-txn-empty-serializable needs a member behind the
// others, as its own test sets up: not here.)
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
				t.Logf("%s: the trigger answered rev %d, fail %d, ok %v, %d results, key-values %+v",
					name, out.Rev, out.Fail, out.Ok, out.NRes, kvsOf(out))
			}
			hist = append(hist, porcupine.Operation{ClientId: 0, Input: in, Call: int64(2 * i), Output: out,
				Return: int64(2*i + 1)})
		}
		if porcupine.CheckOperations(Model(), hist) {
			t.Errorf("%s: the history is legal (fixed at the pin? then Gen may generate it)", name)
		}
	}
	wipe := Input{Kind: KDel, Key: listFrom, End: FromKey}
	// issues/etcd-txn-check-intervals-sibling: a put of k1 in a nested transaction and a delete of k1
	// in a later sibling one; etcd runs both, the model refuses it (FDupKey)
	run("sibling", wipe, Input{Kind: KPut, Key: "k1", Val: "a"},
		Input{Kind: KTxn, NThen: 2, Then0: TOp{Kind: TTxn, Sub: 0}, Then1: TOp{Kind: TTxn, Sub: 1},
			Sub0: Node{NThen: 1, Then0: TOp{Kind: TPut, Key: "k1", Val: "b"}},
			Sub1: Node{NThen: 1, Then0: TOp{Kind: TDel, Key: "k1"}}})
	// issues/etcd-range-sort-none-limit: versions k0 3, k1 2, k2 1; the range sorted by version with
	// no order and limit 1 is k2 (ascending), etcd answers k1 (the first two keys sorted)
	put := func(k string) Input { return Input{Kind: KPut, Key: k, Val: "a"} }
	run("sort-none-limit", wipe, put("k0"), put("k0"), put("k0"), put("k1"), put("k1"), put("k2"),
		Input{Kind: KRange, Key: listFrom, End: listTo,
			Opt: ROpt{Target: SortVersion, Order: OrderNone, Limit: 1}})
}
