// Package txnwork is the KV workload over the API etcd's robustness tester drives (notes/linkv-txn-plan.md,
// stage D), as a library: gets, lists, ranges (sorted, limited, keys only), puts (also with
// IgnoreValue and IgnoreLease), deletes (also of a range or from a key on), transactions (nested,
// with several writes of one key, which etcd refuses) and compare-and-sets of a few keys (Gen, Call,
// Apply), and a model of etcd's KV for porcupine (Model, the Go form of the Lean model
// Proof/github_com/mit_pdos/etcd_grove/examples/lib/txnwork/TxnModel.lean: robustness's EtcdState, a
// key's value, mod revision, version and create revision, the store's revision). Moved verbatim out
// of the single-process driver examples/etcd/txnlin (2026-11-27), which runs it against one
// in-process member, so that the multi-machine example (examples/etcd/dist) imports no driver.
//
// Apply resolves a prophecy with whether the call returned no error (as the retired examples/linkv did), and,
// for a read (a get, a list, a range, a transaction with no write), another with the revision the
// reply was read at. A prophecy has no effect when the program runs.
//
// Requests that trigger a bug still in the etcd fork at the pin are not generated (Gen's comment
// names them, with their issues/ file).
package txnwork

import (
	"context"

	"github.com/anishathalye/porcupine"
	"github.com/goose-lang/primitive"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The kinds of operation (Input.Kind).
const (
	KGet   = 0
	KList  = 1
	KPut   = 2
	KDel   = 3
	KTxn   = 4
	KRange = 5
)

// The kinds of a transaction's comparison (Cmp.Kind): a key's value, version, mod revision or
// create revision, for equality.
const (
	CValue   = 0
	CVersion = 1
	CMod     = 2
	CCreate  = 3
)

// The kinds of a transaction's operation (TOp.Kind).
const (
	TGet   = 0
	TPut   = 1
	TDel   = 2
	TRange = 3
	TTxn   = 4
)

// A put's flags (Input.Ign, TOp.Ign): IgnoreValue (keep the key's value) and IgnoreLease (keep its
// lease: with no leases in the workload, a plain put that needs the key to exist).
const (
	IgnValue = 1
	IgnLease = 2
)

// The deterministic refusals (Output.Fail): a put with IgnValue or IgnLease of a missing key
// (etcd's ErrKeyNotFound, from the apply, the store unchanged), and a transaction writing a key
// twice in one branch (ErrDuplicateKey, from the gRPC handler, before it is proposed).
const (
	FNone        = 0
	FKeyNotFound = 1
	FDupKey      = 2
)

// A range's sort targets and orders (ROpt), as etcd's (clientv3.SortTarget, clientv3.SortOrder).
const (
	SortKey     = 0
	SortVersion = 1
	SortCreate  = 2
	SortMod     = 3
	SortValue   = 4

	OrderNone    = 0
	OrderAscend  = 1
	OrderDescend = 2
)

// FromKey as a range end (Input.End, TOp.End) is every key from the range's key on
// (clientv3.WithFromKey); the empty end is the key alone.
const FromKey = "\x00"

// A Cmp is a comparison of a transaction: the key's value is Val (CValue), or its version, mod
// revision or create revision is Num (0 for a missing key).
type Cmp struct {
	Kind int
	Key  string
	Val  string
	Num  int64
}

// An ROpt is a range's options: sorted by Target in Order, at most Limit key-values (none if 0),
// without values if KeysOnly.
type ROpt struct {
	Target   int
	Order    int
	Limit    int64
	KeysOnly bool
}

// A TOp is an operation of a transaction: a get of Key; a put of Key with Val and the flags Ign; a
// delete of Key, or of the range [Key, End) (End FromKey: from Key on); a range [Key, End) with the
// options Opt; or the nested transaction Sub (0: Input.Sub0, 1: Input.Sub1).
type TOp struct {
	Kind int
	Key  string
	Val  string
	End  string
	Ign  int
	Opt  ROpt
	Sub  int
}

// A Node is a nested transaction: its comparisons, then- and else-operations the first NCmps,
// NThen and NElse of Cmp0, Then0..Then1 and Else0.
type Node struct {
	NCmps int
	Cmp0  Cmp
	NThen int
	Then0 TOp
	Then1 TOp
	NElse int
	Else0 TOp
}

// An Input is an operation: a get of Key, a list of the keys, a put of Key with Val (and the flags
// Ign), a delete of Key (or of [Key, End)), a range [Key, End) with the options Opt, or a
// transaction (If(Cmps).Then(Then).Else(Else): its comparisons, then- and else-operations the
// first NCmps, NThen and NElse of Cmp0, Then0..Then2 and Else0; its nested transactions Sub0 and
// Sub1, Sub0 reached from the top only, Sub1 from Sub0 or the top: nodeTx). An Input is a plain
// value (no slice: porcupine's model decodes it purely, Proof/.../linkvtxn).
type Input struct {
	Kind  int
	Key   string
	Val   string
	NCmps int
	Cmp0  Cmp
	NThen int
	Then0 TOp
	Then1 TOp
	Then2 TOp
	NElse int
	Else0 TOp
	End   string
	Ign   int
	Opt   ROpt
	Sub0  Node
	Sub1  Node
}

// The most comparisons, then- and else-operations a transaction has (Input's fields), a nested
// one (Node's), and the most results a transaction's output holds (Output's).
const (
	MaxCmps    = 1
	MaxThen    = 3
	MaxElse    = 1
	MaxSubThen = 2
	MaxSubElse = 1
	MaxRes     = 7
)

// A tx is a transaction's comparisons and branches, and its place: -1 the top, i Input's Sub<i>.
type tx struct {
	cmps []Cmp
	then []TOp
	els  []TOp
	idx  int
}

// topTx is an input's transaction.
func topTx(in Input) tx {
	cmps := []Cmp{}
	if in.NCmps > 0 {
		cmps = append(cmps, in.Cmp0)
	}
	then := []TOp{}
	if in.NThen > 0 {
		then = append(then, in.Then0)
	}
	if in.NThen > 1 {
		then = append(then, in.Then1)
	}
	if in.NThen > 2 {
		then = append(then, in.Then2)
	}
	els := []TOp{}
	if in.NElse > 0 {
		els = append(els, in.Else0)
	}
	return tx{cmps: cmps, then: then, els: els, idx: -1}
}

// nodeOf is node n's transaction at place idx.
func nodeOf(n Node, idx int) tx {
	cmps := []Cmp{}
	if n.NCmps > 0 {
		cmps = append(cmps, n.Cmp0)
	}
	then := []TOp{}
	if n.NThen > 0 {
		then = append(then, n.Then0)
	}
	if n.NThen > 1 {
		then = append(then, n.Then1)
	}
	els := []TOp{}
	if n.NElse > 0 {
		els = append(els, n.Else0)
	}
	return tx{cmps: cmps, then: then, els: els, idx: idx}
}

// nodeTx is the nested transaction sub of an operation of the transaction at place from: Sub0 or
// Sub1, only below from (so that nesting ends); any other reference is an empty transaction.
func nodeTx(in Input, from int, sub int) tx {
	if sub == 0 && from < 0 {
		return nodeOf(in.Sub0, 0)
	}
	if sub == 1 && from < 1 {
		return nodeOf(in.Sub1, 1)
	}
	return tx{cmps: []Cmp{}, then: []TOp{}, els: []TOp{}, idx: 1}
}

// cmpsOf, thenOf and elseOf are an input's top-level comparisons and branches (new slices).
func cmpsOf(in Input) []Cmp { return topTx(in).cmps }
func thenOf(in Input) []TOp { return topTx(in).then }
func elseOf(in Input) []TOp { return topTx(in).els }

// A VR is a key's value, mod revision, version and create revision.
type VR struct {
	Val    string
	Mod    int64
	Ver    int64
	Create int64
}

// A KV is a key with its value.
type KV struct {
	Key string
	R   VR
}

// A TRes is a transaction operation's result: a get's (Found, R), a put's, a delete's count N, a
// range's key-values (the first NKVs of KV0..KV2), Count and More, a nested transaction's verdict
// Ok (its operations' results follow it in the output).
type TRes struct {
	Kind  int
	Found bool
	R     VR
	N     int64
	Ok    bool
	NKVs  int
	KV0   KV
	KV1   KV
	KV2   KV
	Count int64
	More  bool
}

// An Output is an operation's result: Err if the call returned an error with an unknown outcome;
// Fail if it returned one of the deterministic refusals; otherwise the reply's revision and, by the
// input's kind, a get's (Found, R), a list's or a range's key-values (the first NKVs of KV0..KV2;
// a range's Count and More), a delete's count N, a transaction's verdict Ok and its operations'
// results (the first NRes of Res0..Res6), in order, each nested transaction's result followed by
// its operations' results. More results than the fields hold leave the count above them, which the
// model rejects. A plain value, as Input.
type Output struct {
	Err   bool
	Fail  int
	Rev   int64
	Found bool
	R     VR
	N     int64
	Ok    bool
	NRes  int
	Res0  TRes
	Res1  TRes
	Res2  TRes
	Res3  TRes
	Res4  TRes
	Res5  TRes
	Res6  TRes
	NKVs  int
	KV0   KV
	KV1   KV
	KV2   KV
	Count int64
	More  bool
}

// resOf is a transaction output's results (a new slice; at most MaxRes).
func resOf(o Output) []TRes {
	all := []TRes{o.Res0, o.Res1, o.Res2, o.Res3, o.Res4, o.Res5, o.Res6}
	n := o.NRes
	if n > MaxRes {
		n = MaxRes
	}
	if n < 0 {
		n = 0
	}
	return append([]TRes{}, all[:n]...)
}

// kvsOf is a list's or range's key-values (a new slice; at most 3).
func kvsOf(o Output) []KV {
	return kvs3(o.NKVs, o.KV0, o.KV1, o.KV2)
}

// tkvsOf is a transaction range's key-values (a new slice; at most 3).
func tkvsOf(r TRes) []KV {
	return kvs3(r.NKVs, r.KV0, r.KV1, r.KV2)
}

func kvs3(n int, a, b, c KV) []KV {
	out := []KV{}
	if n > 0 {
		out = append(out, a)
	}
	if n > 1 {
		out = append(out, b)
	}
	if n > 2 {
		out = append(out, c)
	}
	return out
}

// withRes is o with the results rs (their count; the first MaxRes).
func withRes(o Output, rs []TRes) Output {
	o.NRes = len(rs)
	if len(rs) > 0 {
		o.Res0 = rs[0]
	}
	if len(rs) > 1 {
		o.Res1 = rs[1]
	}
	if len(rs) > 2 {
		o.Res2 = rs[2]
	}
	if len(rs) > 3 {
		o.Res3 = rs[3]
	}
	if len(rs) > 4 {
		o.Res4 = rs[4]
	}
	if len(rs) > 5 {
		o.Res5 = rs[5]
	}
	if len(rs) > 6 {
		o.Res6 = rs[6]
	}
	return o
}

// withKVs is o with the key-values kvs (their count; the first 3).
func withKVs(o Output, kvs []KV) Output {
	o.NKVs = len(kvs)
	if len(kvs) > 0 {
		o.KV0 = kvs[0]
	}
	if len(kvs) > 1 {
		o.KV1 = kvs[1]
	}
	if len(kvs) > 2 {
		o.KV2 = kvs[2]
	}
	return o
}

// withTKVs is r with the key-values kvs (their count; the first 3).
func withTKVs(r TRes, kvs []KV) TRes {
	r.NKVs = len(kvs)
	if len(kvs) > 0 {
		r.KV0 = kvs[0]
	}
	if len(kvs) > 1 {
		r.KV1 = kvs[1]
	}
	if len(kvs) > 2 {
		r.KV2 = kvs[2]
	}
	return r
}

// The workload's keys, in order, and what List lists: the range [listFrom, listTo), which holds
// them.
const listFrom = "k"
const listTo = "l"

// workloadKeys are the keys Gen picks from (sorted), as a function so that the package's
// initializer runs no code.
func workloadKeys() []string {
	return []string{"k0", "k1", "k2"}
}

// ---------------------------------------------------------------------------------------------
// The model (TxnModel.lean's mStep, over configurations with pending failed writes)

// An entry of the store: a key and its value.
type entry struct {
	key string
	r   VR
}

// A store at a revision: its entries sorted by key, and the revision.
type store struct {
	kvs []entry
	rev int64
}

// A configuration: a store and the failed writes that may still take effect.
type mcfg struct {
	st   store
	pend []Input
}

// A state is the set of configurations the history may have reached: sorted by cmpConfig, without
// duplicates.
type state []mcfg

func lookup(kvs []entry, k string) (VR, bool) {
	for _, e := range kvs {
		if e.key == k {
			return e.r, true
		}
	}
	return VR{}, false
}

// setKey returns kvs with k's value r (a new slice, sorted).
func setKey(kvs []entry, k string, r VR) []entry {
	out := make([]entry, 0, len(kvs)+1)
	done := false
	for _, e := range kvs {
		if !done && k <= e.key {
			out = append(out, entry{key: k, r: r})
			done = true
			if e.key == k {
				continue
			}
		}
		out = append(out, e)
	}
	if !done {
		out = append(out, entry{key: k, r: r})
	}
	return out
}

// inRange reports whether the key k is in the range of key and end: k itself if end is empty,
// from key on if end is FromKey, else [key, end) (empty if end <= key).
func inRange(k string, key string, end string) bool {
	if end == "" {
		return k == key
	}
	if end == FromKey {
		return key <= k
	}
	return key <= k && k < end
}

// delRange returns kvs without the keys in the range of key and end (a new slice), and how many
// it removed.
func delRange(kvs []entry, key string, end string) ([]entry, int64) {
	out := make([]entry, 0, len(kvs))
	n := int64(0)
	for _, e := range kvs {
		if inRange(e.key, key, end) {
			n++
		} else {
			out = append(out, e)
		}
	}
	return out, n
}

// put returns kvs after a put of k with v at revision r: the key's version one more, its create
// revision kept (r for a new key).
func put(kvs []entry, r int64, k string, v string) []entry {
	old, ok := lookup(kvs, k)
	ver := int64(1)
	cr := r
	if ok {
		ver = old.Ver + 1
		cr = old.Create
	}
	return setKey(kvs, k, VR{Val: v, Mod: r, Ver: ver, Create: cr})
}

// putIgn is put with the flags ign: with IgnValue the key keeps its value (the key exists: a put
// with a flag of a missing key is refused before it runs, ignOk); IgnLease changes nothing more,
// as the workload has no leases.
func putIgn(kvs []entry, r int64, k string, v string, ign int) []entry {
	if ign&IgnValue != 0 {
		old, _ := lookup(kvs, k)
		return put(kvs, r, k, old.Val)
	}
	return put(kvs, r, k, v)
}

// holds is a comparison's verdict on the store (TxnModel.lean's MCmp.holds).
func holds(kvs []entry, c Cmp) bool {
	r, ok := lookup(kvs, c.Key)
	if c.Kind == CValue {
		return ok && r.Val == c.Val
	}
	if c.Kind == CVersion {
		return r.Ver == c.Num
	}
	if c.Kind == CCreate {
		return r.Create == c.Num
	}
	return r.Mod == c.Num
}

// holdsAll is a transaction's verdict: all its comparisons hold.
func holdsAll(kvs []entry, cmps []Cmp) bool {
	for _, c := range cmps {
		if !holds(kvs, c) {
			return false
		}
	}
	return true
}

// effOrder is the order etcd sorts a range in: by key ascending (OrderNone: the store's order)
// unless the order is OrderDescend; another target's OrderNone is OrderAscend.
func effOrder(o ROpt) int {
	if o.Target == SortKey {
		if o.Order == OrderDescend {
			return OrderDescend
		}
		return OrderNone
	}
	if o.Order == OrderNone {
		return OrderAscend
	}
	return o.Order
}

// tgtCmp compares two key-values by a sort target (-1, 0, 1).
func tgtCmp(a, b KV, target int) int {
	if target == SortVersion {
		return cmpInt(a.R.Ver, b.R.Ver)
	}
	if target == SortCreate {
		return cmpInt(a.R.Create, b.R.Create)
	}
	if target == SortMod {
		return cmpInt(a.R.Mod, b.R.Mod)
	}
	if target == SortValue {
		return cmpStr(a.R.Val, b.R.Val)
	}
	return cmpStr(a.Key, b.Key)
}

// rangeAll is a range's key-values on the store, sorted as etcd sorts them (ties in key order;
// etcd's own order of ties is unspecified, which rangeMatch allows), without values if KeysOnly,
// before the limit; and the range's count.
func rangeAll(kvs []entry, key string, end string, o ROpt) ([]KV, int64) {
	out := []KV{}
	for _, e := range kvs {
		if inRange(e.key, key, end) {
			out = append(out, KV{Key: e.key, R: e.r})
		}
	}
	ord := effOrder(o)
	if ord != OrderNone {
		// insertion sort: stable
		for i := 1; i < len(out); i++ {
			for j := i; j > 0; j-- {
				c := tgtCmp(out[j], out[j-1], o.Target)
				if ord == OrderDescend {
					c = -c
				}
				if c >= 0 {
					break
				}
				out[j], out[j-1] = out[j-1], out[j]
			}
		}
	}
	if o.KeysOnly {
		for i := range out {
			out[i].R.Val = ""
		}
	}
	return out, int64(len(out))
}

// more is a range's More: a limit below the count.
func more(o ROpt, count int64) bool {
	return o.Limit > 0 && count > o.Limit
}

// A wset is the writes of a transaction's branch, nested transactions' included: the keys put and
// the ranges deleted (key, end).
type wset struct {
	puts    []string
	delKeys []string
	delEnds []string
}

func (w wset) covers(k string) bool {
	for _, p := range w.puts {
		if p == k {
			return true
		}
	}
	for i := range w.delKeys {
		if inRange(k, w.delKeys[i], w.delEnds[i]) {
			return true
		}
	}
	return false
}

func union(a, b wset) wset {
	out := wset{puts: append([]string{}, a.puts...), delKeys: append([]string{}, a.delKeys...),
		delEnds: append([]string{}, a.delEnds...)}
	for _, p := range b.puts {
		if !(wset{puts: out.puts}).covers(p) {
			out.puts = append(out.puts, p)
		}
	}
	out.delKeys = append(out.delKeys, b.delKeys...)
	out.delEnds = append(out.delEnds, b.delEnds...)
	return out
}

// branchOk is etcd's rule against writing a key twice (the gRPC handler's checkIntervals, which
// refuses with ErrDuplicateKey) for a branch ops of the transaction at place from: no key is put
// by two operations of the branch, or put by one and in a range another deletes, counting a nested
// transaction's writes (of both its branches) as one operation's, whose two branches may write the
// same key (only one runs); each nested branch obeys the rule itself. Deletes may overlap. Its
// writes.
//
// The rule is symmetric: etcd's checkIntervals misses a put in a nested transaction followed by a
// delete of the key in a later sibling nested transaction (issues/etcd-txn-check-intervals-sibling,
// live at the pin), which Gen does not generate (a branch holds at most one nested transaction).
func branchOk(in Input, from int, ops []TOp) (wset, bool) {
	items := []wset{}
	for _, op := range ops {
		if op.Kind == TPut {
			items = append(items, wset{puts: []string{op.Key}})
		} else if op.Kind == TDel {
			items = append(items, wset{delKeys: []string{op.Key}, delEnds: []string{op.End}})
		} else if op.Kind == TTxn {
			t := nodeTx(in, from, op.Sub)
			wt, ok1 := branchOk(in, t.idx, t.then)
			we, ok2 := branchOk(in, t.idx, t.els)
			if !ok1 || !ok2 {
				return wset{}, false
			}
			items = append(items, union(wt, we))
		}
	}
	all := wset{}
	for i := range items {
		for j := range items {
			if i == j {
				continue
			}
			for _, p := range items[i].puts {
				if items[j].covers(p) {
					return wset{}, false
				}
			}
		}
		all = union(all, items[i])
	}
	return all, true
}

// ignOk reports whether every put with a flag the transaction t runs (in the branches its
// comparisons choose on the store before it, nested ones' included) is of a key in that store
// (etcd's checkTxn; else ErrKeyNotFound).
func ignOk(in Input, pre []entry, t tx) bool {
	ops := t.els
	if holdsAll(pre, t.cmps) {
		ops = t.then
	}
	for _, op := range ops {
		if op.Kind == TPut && op.Ign != 0 {
			if _, ok := lookup(pre, op.Key); !ok {
				return false
			}
		}
		if op.Kind == TTxn && !ignOk(in, pre, nodeTx(in, t.idx, op.Sub)) {
			return false
		}
	}
	return true
}

// runTx runs the transaction t at revision r (TxnModel.lean's runOps): its comparisons (nested
// ones' too) on the store before the transaction, pre; the operations of the branch they choose in
// order on the store as it goes. The store after them, their results and the operations they are
// the results of (in order, a nested transaction's followed by its operations'), whether they
// changed the store, and the verdict.
func runTx(in Input, pre []entry, kvs []entry, r int64, t tx) ([]entry, []TRes, []TOp, bool, bool) {
	ok := holdsAll(pre, t.cmps)
	ops := t.els
	if ok {
		ops = t.then
	}
	res := []TRes{}
	rops := []TOp{}
	changed := false
	for _, op := range ops {
		if op.Kind == TGet {
			v, found := lookup(kvs, op.Key)
			res = append(res, TRes{Kind: TGet, Found: found, R: v})
			rops = append(rops, op)
		} else if op.Kind == TPut {
			kvs = putIgn(kvs, r, op.Key, op.Val, op.Ign)
			res = append(res, TRes{Kind: TPut})
			rops = append(rops, op)
			changed = true
		} else if op.Kind == TDel {
			var n int64
			kvs, n = delRange(kvs, op.Key, op.End)
			res = append(res, TRes{Kind: TDel, N: n})
			rops = append(rops, op)
			if n > 0 {
				changed = true
			}
		} else if op.Kind == TRange {
			all, count := rangeAll(kvs, op.Key, op.End, op.Opt)
			res = append(res, withTKVs(TRes{Kind: TRange, Count: count, More: more(op.Opt, count)}, all))
			rops = append(rops, op)
		} else if op.Kind == TTxn {
			sub := nodeTx(in, t.idx, op.Sub)
			nkvs, nres, nops, nch, nok := runTx(in, pre, kvs, r, sub)
			res = append(res, TRes{Kind: TTxn, Ok: nok})
			rops = append(rops, op)
			res = append(res, nres...)
			rops = append(rops, nops...)
			kvs = nkvs
			if nch {
				changed = true
			}
		}
	}
	return kvs, res, rops, changed, ok
}

// mrun is an operation's effect on the store, its output (a range's key-values all of the
// range's, before the limit: rangeMatch applies it) and, for a transaction, the operations of its
// results (TxnModel.lean's mStep).
func mrun(in Input, st store) (store, Output, []TOp) {
	if in.Kind == KGet {
		v, ok := lookup(st.kvs, in.Key)
		return st, Output{Rev: st.rev, Found: ok, R: v}, nil
	}
	if in.Kind == KList {
		kvs := make([]KV, 0, len(st.kvs))
		for _, e := range st.kvs {
			kvs = append(kvs, KV{Key: e.key, R: e.r})
		}
		return st, withKVs(Output{Rev: st.rev}, kvs), nil
	}
	if in.Kind == KRange {
		all, count := rangeAll(st.kvs, in.Key, in.End, in.Opt)
		return st, withKVs(Output{Rev: st.rev, Count: count, More: more(in.Opt, count)}, all), nil
	}
	if in.Kind == KPut {
		if in.Ign != 0 {
			if _, ok := lookup(st.kvs, in.Key); !ok {
				return st, Output{Fail: FKeyNotFound}, nil
			}
		}
		r := st.rev + 1
		return store{kvs: putIgn(st.kvs, r, in.Key, in.Val, in.Ign), rev: r}, Output{Rev: r}, nil
	}
	if in.Kind == KDel {
		kvs, n := delRange(st.kvs, in.Key, in.End)
		if n > 0 {
			r := st.rev + 1
			return store{kvs: kvs, rev: r}, Output{Rev: r, N: n}, nil
		}
		return st, Output{Rev: st.rev, N: 0}, nil
	}
	t := topTx(in)
	_, ok1 := branchOk(in, t.idx, t.then)
	_, ok2 := branchOk(in, t.idx, t.els)
	if !ok1 || !ok2 {
		return st, Output{Fail: FDupKey}, nil
	}
	if !ignOk(in, st.kvs, t) {
		return st, Output{Fail: FKeyNotFound}, nil
	}
	kvs, res, ops, changed, ok := runTx(in, st.kvs, st.kvs, st.rev+1, t)
	rev := st.rev
	if changed {
		rev = st.rev + 1
	}
	return store{kvs: kvs, rev: rev}, withRes(Output{Rev: rev, Ok: ok}, res), ops
}

// mstep is an operation's effect on the store and its output.
func mstep(in Input, st store) (store, Output) {
	st2, o, _ := mrun(in, st)
	return st2, o
}

// opWrites reports whether a transaction's operation may write.
func opWrites(in Input, from int, op TOp) bool {
	if op.Kind == TPut || op.Kind == TDel {
		return true
	}
	if op.Kind != TTxn {
		return false
	}
	t := nodeTx(in, from, op.Sub)
	return txWrites(in, t)
}

func txWrites(in Input, t tx) bool {
	for _, op := range t.then {
		if opWrites(in, t.idx, op) {
			return true
		}
	}
	for _, op := range t.els {
		if opWrites(in, t.idx, op) {
			return true
		}
	}
	return false
}

// isWrite reports whether an operation may write (a failed one may take effect later).
func isWrite(in Input) bool {
	if in.Kind == KPut || in.Kind == KDel {
		return true
	}
	if in.Kind != KTxn {
		return false
	}
	return txWrites(in, topTx(in))
}

func vrEqual(a, b VR) bool {
	return a.Val == b.Val && a.Mod == b.Mod && a.Ver == b.Ver && a.Create == b.Create
}

func kvEqual(a, b KV) bool {
	return a.Key == b.Key && vrEqual(a.R, b.R)
}

// rangeMatch compares a range's reply (key-values got, count, more) with the model's (all the
// range's key-values, sorted; count; more) for the options o: the same count and More, the first
// Limit of the model's key-values in number, each one of the range's (distinct keys), with the
// sort target's values the model's in order. So the reply is the first Limit key-values of some
// order of the range sorted by the target: etcd sorts with sort.Sort, which may order ties any way.
func rangeMatch(o ROpt, got []KV, gc int64, gm bool, all []KV, mc int64, mm bool) bool {
	n := len(all)
	if o.Limit > 0 && int64(n) > o.Limit {
		n = int(o.Limit)
	}
	if gc != mc || gm != mm || len(got) != n {
		return false
	}
	for i := range got {
		if tgtCmp(got[i], all[i], o.Target) != 0 {
			return false
		}
		in := false
		for _, kv := range all {
			if kvEqual(kv, got[i]) {
				in = true
			}
		}
		if !in {
			return false
		}
		for j := 0; j < i; j++ {
			if got[j].Key == got[i].Key {
				return false
			}
		}
	}
	return true
}

// outEqual compares an output with the model's for the input in (only the fields its kind
// answers), ops the operations of the model's transaction results.
func outEqual(in Input, ops []TOp, a, b Output) bool {
	if a.Err || b.Err || a.Fail != b.Fail {
		return false
	}
	if a.Fail != FNone {
		return true
	}
	if a.Rev != b.Rev {
		return false
	}
	kind := in.Kind
	if kind == KGet {
		return a.Found == b.Found && (!a.Found || vrEqual(a.R, b.R))
	}
	if kind == KList {
		if a.NKVs != b.NKVs || a.NKVs > 3 {
			return false
		}
		ak := kvsOf(a)
		bk := kvsOf(b)
		for i := range ak {
			if !kvEqual(ak[i], bk[i]) {
				return false
			}
		}
		return true
	}
	if kind == KRange {
		return a.NKVs <= 3 && b.NKVs <= 3 &&
			rangeMatch(in.Opt, kvsOf(a), a.Count, a.More, kvsOf(b), b.Count, b.More)
	}
	if kind == KPut {
		return true
	}
	if kind == KDel {
		return a.N == b.N
	}
	if a.Ok != b.Ok || a.NRes != b.NRes || a.NRes > MaxRes || len(ops) != b.NRes {
		return false
	}
	ar := resOf(a)
	br := resOf(b)
	for i := range ar {
		if !resEqual(ops[i], ar[i], br[i]) {
			return false
		}
	}
	return true
}

// resEqual compares a transaction operation's result with the model's, op the operation (only
// the fields its kind answers: a get's (Found, R), a delete's N, a range's as rangeMatch, a nested
// transaction's verdict).
func resEqual(op TOp, x, y TRes) bool {
	if x.Kind != y.Kind {
		return false
	}
	if x.Kind == TGet {
		return x.Found == y.Found && (!x.Found || vrEqual(x.R, y.R))
	}
	if x.Kind == TDel {
		return x.N == y.N
	}
	if x.Kind == TRange {
		return x.NKVs <= 3 && y.NKVs <= 3 &&
			rangeMatch(op.Opt, tkvsOf(x), x.Count, x.More, tkvsOf(y), y.Count, y.More)
	}
	if x.Kind == TTxn {
		return x.Ok == y.Ok
	}
	return true
}

func inputEqual(a, b Input) bool {
	return a == b
}

func storeEqual(a, b store) bool {
	if a.rev != b.rev || len(a.kvs) != len(b.kvs) {
		return false
	}
	for i := range a.kvs {
		if a.kvs[i].key != b.kvs[i].key || !vrEqual(a.kvs[i].r, b.kvs[i].r) {
			return false
		}
	}
	return true
}

func configEqual(a, b mcfg) bool {
	if !storeEqual(a.st, b.st) || len(a.pend) != len(b.pend) {
		return false
	}
	for i := range a.pend {
		if !inputEqual(a.pend[i], b.pend[i]) {
			return false
		}
	}
	return true
}

// cmpInt is -1, 0 or 1 as a is below, equal to or above b.
func cmpInt(a, b int64) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

// cmpStr is -1, 0 or 1 as a is below, equal to or above b.
func cmpStr(a, b string) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func cmpBool(a, b bool) int {
	if a == b {
		return 0
	}
	if b {
		return -1
	}
	return 1
}

func cmpROpt(a, b ROpt) int {
	if c := cmpInt(int64(a.Target), int64(b.Target)); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.Order), int64(b.Order)); c != 0 {
		return c
	}
	if c := cmpInt(a.Limit, b.Limit); c != 0 {
		return c
	}
	return cmpBool(a.KeysOnly, b.KeysOnly)
}

func cmpTOp(a, b TOp) int {
	if c := cmpInt(int64(a.Kind), int64(b.Kind)); c != 0 {
		return c
	}
	if c := cmpStr(a.Key, b.Key); c != 0 {
		return c
	}
	if c := cmpStr(a.Val, b.Val); c != 0 {
		return c
	}
	if c := cmpStr(a.End, b.End); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.Ign), int64(b.Ign)); c != 0 {
		return c
	}
	if c := cmpROpt(a.Opt, b.Opt); c != 0 {
		return c
	}
	return cmpInt(int64(a.Sub), int64(b.Sub))
}

func cmpCmp(a, b Cmp) int {
	if c := cmpInt(int64(a.Kind), int64(b.Kind)); c != 0 {
		return c
	}
	if c := cmpStr(a.Key, b.Key); c != 0 {
		return c
	}
	if c := cmpStr(a.Val, b.Val); c != 0 {
		return c
	}
	return cmpInt(a.Num, b.Num)
}

func cmpNode(a, b Node) int {
	if c := cmpInt(int64(a.NCmps), int64(b.NCmps)); c != 0 {
		return c
	}
	if c := cmpCmp(a.Cmp0, b.Cmp0); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.NThen), int64(b.NThen)); c != 0 {
		return c
	}
	if c := cmpTOp(a.Then0, b.Then0); c != 0 {
		return c
	}
	if c := cmpTOp(a.Then1, b.Then1); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.NElse), int64(b.NElse)); c != 0 {
		return c
	}
	return cmpTOp(a.Else0, b.Else0)
}

// cmpInput is a total order on inputs (field by field; 0 exactly when inputEqual).
func cmpInput(a, b Input) int {
	if c := cmpInt(int64(a.Kind), int64(b.Kind)); c != 0 {
		return c
	}
	if c := cmpStr(a.Key, b.Key); c != 0 {
		return c
	}
	if c := cmpStr(a.Val, b.Val); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.NCmps), int64(b.NCmps)); c != 0 {
		return c
	}
	if c := cmpCmp(a.Cmp0, b.Cmp0); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.NThen), int64(b.NThen)); c != 0 {
		return c
	}
	if c := cmpTOp(a.Then0, b.Then0); c != 0 {
		return c
	}
	if c := cmpTOp(a.Then1, b.Then1); c != 0 {
		return c
	}
	if c := cmpTOp(a.Then2, b.Then2); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.NElse), int64(b.NElse)); c != 0 {
		return c
	}
	if c := cmpTOp(a.Else0, b.Else0); c != 0 {
		return c
	}
	if c := cmpStr(a.End, b.End); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.Ign), int64(b.Ign)); c != 0 {
		return c
	}
	if c := cmpROpt(a.Opt, b.Opt); c != 0 {
		return c
	}
	if c := cmpNode(a.Sub0, b.Sub0); c != 0 {
		return c
	}
	return cmpNode(a.Sub1, b.Sub1)
}

func cmpVR(a, b VR) int {
	if c := cmpStr(a.Val, b.Val); c != 0 {
		return c
	}
	if c := cmpInt(a.Mod, b.Mod); c != 0 {
		return c
	}
	if c := cmpInt(a.Ver, b.Ver); c != 0 {
		return c
	}
	return cmpInt(a.Create, b.Create)
}

// cmpStore is a total order on stores (the revision, the size, then the entries in order).
func cmpStore(a, b store) int {
	if c := cmpInt(a.rev, b.rev); c != 0 {
		return c
	}
	if c := cmpInt(int64(len(a.kvs)), int64(len(b.kvs))); c != 0 {
		return c
	}
	for i := range a.kvs {
		if c := cmpStr(a.kvs[i].key, b.kvs[i].key); c != 0 {
			return c
		}
		if c := cmpVR(a.kvs[i].r, b.kvs[i].r); c != 0 {
			return c
		}
	}
	return 0
}

// cmpConfig is a total order on configurations (the store, then the pending writes compared by
// length, then element by element; 0 exactly when configEqual).
func cmpConfig(a, b mcfg) int {
	if c := cmpStore(a.st, b.st); c != 0 {
		return c
	}
	if c := cmpInt(int64(len(a.pend)), int64(len(b.pend))); c != 0 {
		return c
	}
	for i := range a.pend {
		if c := cmpInput(a.pend[i], b.pend[i]); c != 0 {
			return c
		}
	}
	return 0
}

// addConfig returns s with c (s sorted by cmpConfig without duplicates, and so the result): a
// binary search for c's place, then an insertion there unless c is already in s. It may reuse
// s's array: s is the caller's own.
func addConfig(s state, c mcfg) state {
	lo := 0
	hi := len(s)
	for lo < hi {
		mid := lo + (hi-lo)/2
		r := cmpConfig(s[mid], c)
		if r == 0 {
			return s
		}
		if r < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	s = append(s, c)
	for j := len(s) - 1; j > lo; j-- {
		s[j] = s[j-1]
	}
	s[lo] = c
	return s
}

// removeAt returns pend without its i-th input (a new slice).
func removeAt(pend []Input, i int) []Input {
	out := make([]Input, 0, len(pend))
	out = append(out, pend[:i]...)
	return append(out, pend[i+1:]...)
}

// closure adds to s every configuration reachable by pending writes taking effect.
func closure(s state) state {
	out := state{}
	work := append([]mcfg{}, s...)
	for len(work) > 0 {
		c := work[len(work)-1]
		work = work[:len(work)-1]
		n := len(out)
		out = addConfig(out, c)
		if len(out) == n {
			continue
		}
		for i, w := range c.pend {
			st, _ := mstep(w, c.st)
			work = append(work, mcfg{st: st, pend: removeAt(c.pend, i)})
		}
	}
	return out
}

// step returns the configurations c steps to by (in, out): a call that returned no error took
// effect and answered the model's output; a failed write becomes pending; a failed read does
// nothing.
func step(c mcfg, in Input, out Output) []mcfg {
	if out.Err {
		if isWrite(in) {
			pend := make([]Input, 0, len(c.pend)+1)
			pend = append(pend, in)
			pend = append(pend, c.pend...)
			return []mcfg{{st: c.st, pend: pend}}
		}
		return []mcfg{c}
	}
	st, o, ops := mrun(in, c.st)
	if !outEqual(in, ops, out, o) {
		return nil
	}
	return []mcfg{{st: st, pend: c.pend}}
}

// Model is etcd's KV as a porcupine model: the store starts empty at revision 1; a call that
// returned no error took effect at once and answered as the model; a call refused
// deterministically (Output.Fail) did nothing and was refused as the model refuses it; a failed
// write may take effect at any later time, or never; a failed read constrains nothing.
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return state{mcfg{st: store{rev: 1}}} },
		Step: func(st, input, output any) (bool, any) {
			in := input.(Input)
			out := output.(Output)
			next := state{}
			for _, c := range st.(state) {
				for _, d := range step(c, in, out) {
					next = addConfig(next, d)
				}
			}
			next = closure(next)
			return len(next) > 0, next
		},
		Equal: func(a, b any) bool {
			sa := a.(state)
			sb := b.(state)
			if len(sa) != len(sb) {
				return false
			}
			for i := range sa {
				if !configEqual(sa[i], sb[i]) {
					return false
				}
			}
			return true
		},
	}
}

// ---------------------------------------------------------------------------------------------
// The workload (robustness's EtcdPutDeleteLease traffic, without leases and stale reads, and with
// the rest of the KV API's requests: ranges with options, flagged puts, ranged deletes, nested
// transactions, several writes of one key in a transaction)

// genFrom is the operation Gen picks with the random numbers rnd gives, by weight (out of 100):
// a get (13), a list (6), a put (17), a put with IgnoreValue, IgnoreLease or both (4), a delete
// (5), a delete of a range or from a key on (4), a range with options (9), a transaction of up to
// three operations on distinct keys (10), a compare-and-set (5): if the key's value, version or
// mod revision is as guessed, put a new value, else get it; or a mixed transaction (27): genMixed.
//
// Not generated, as they trigger bugs live at the etcd fork's pin (the workload would fail on them):
// a top-level transaction with no operation (issues/etcd-txn-empty-serializable: answered without
// the read index), a range sorted by a target other than the key with no order and a limit
// (issues/etcd-range-sort-none-limit: genOpt), two nested transactions in one branch
// (issues/etcd-txn-check-intervals-sibling: genMixed).
func genFrom(rnd func() uint64) Input {
	pick := func(m uint64) uint64 { return rnd() % m }
	keys := workloadKeys()
	vals := []string{"a", "b", "c", "d"}
	w := pick(100)
	ki := pick(uint64(len(keys)))
	vi := pick(uint64(len(vals)))
	k := keys[ki]
	v := vals[vi]
	if w < 13 {
		return Input{Kind: KGet, Key: k}
	}
	if w < 19 {
		return Input{Kind: KList}
	}
	if w < 36 {
		return Input{Kind: KPut, Key: k, Val: v}
	}
	if w < 40 {
		ign := int(1 + pick(3))
		return Input{Kind: KPut, Key: k, Val: ignVal(ign, v), Ign: ign}
	}
	if w < 45 {
		return Input{Kind: KDel, Key: k}
	}
	if w < 49 {
		return Input{Kind: KDel, Key: k, End: genEnd(pick)}
	}
	if w < 58 {
		return Input{Kind: KRange, Key: genStart(pick), End: genRangeEnd(pick), Opt: genOpt(pick)}
	}
	if w < 68 {
		// one to three operations, on the keys from ki on (distinct)
		cnt := pick(3)
		k0 := pick(3)
		k1 := pick(3)
		k2 := pick(3)
		return Input{Kind: KTxn, NThen: int(cnt) + 1,
			Then0: TOp{Kind: int(k0), Key: keys[ki], Val: v},
			Then1: TOp{Kind: int(k1), Key: keys[(ki+1)%uint64(len(keys))], Val: v},
			Then2: TOp{Kind: int(k2), Key: keys[(ki+2)%uint64(len(keys))], Val: v}}
	}
	if w < 73 {
		ck := pick(3)
		guess := pick(4)
		nv := vals[(vi+1)%uint64(len(vals))]
		return Input{Kind: KTxn, NCmps: 1, Cmp0: Cmp{Kind: int(ck), Key: k, Val: v, Num: int64(guess)},
			NThen: 1, Then0: TOp{Kind: TPut, Key: k, Val: nv}, NElse: 1, Else0: TOp{Kind: TGet, Key: k}}
	}
	return genMixed(pick)
}

// ignVal is a flagged put's value: none with IgnoreValue (etcd refuses a value with it).
func ignVal(ign int, v string) string {
	if ign&IgnValue != 0 {
		return ""
	}
	return v
}

// genStart is a range's first key: the list's (every key) or a workload key.
func genStart(pick func(uint64) uint64) string {
	return []string{listFrom, "k0", "k1", "k2"}[pick(4)]
}

// genEnd is a ranged delete's end: from the key on, or below k1, k2 or the list's end.
func genEnd(pick func(uint64) uint64) string {
	return []string{FromKey, "k1", "k2", listTo}[pick(4)]
}

// genRangeEnd is a range's end: the key alone, or genEnd's.
func genRangeEnd(pick func(uint64) uint64) string {
	return []string{"", FromKey, "k1", "k2", listTo}[pick(5)]
}

// genOpt is a range's options: any target and order, a limit of 0 (none) to 2, keys only or not;
// but no limit with OrderNone and a target other than the key (issues/etcd-range-sort-none-limit,
// live at the pin: etcd reads only limit+1 keys in key order before sorting them).
func genOpt(pick func(uint64) uint64) ROpt {
	o := ROpt{Target: int(pick(5)), Order: int(pick(3)), Limit: int64(pick(3)), KeysOnly: pick(2) == 1}
	if o.Order == OrderNone && o.Target != SortKey {
		o.Limit = 0
	}
	return o
}

// genCmp is a comparison of any kind of a random key.
func genCmp(pick func(uint64) uint64) Cmp {
	keys := workloadKeys()
	vals := []string{"a", "b", "c", "d"}
	return Cmp{Kind: int(pick(4)), Key: keys[pick(3)], Val: vals[pick(4)], Num: int64(pick(4))}
}

// genTOp is a transaction's operation, not a nested transaction: a get, a put (a third of them
// flagged), a delete (half of them of a range) or a range, of a random key.
func genTOp(pick func(uint64) uint64) TOp {
	keys := workloadKeys()
	vals := []string{"a", "b", "c", "d"}
	kind := int(pick(4))
	k := keys[pick(3)]
	v := vals[pick(4)]
	if kind == TPut {
		ign := 0
		if pick(3) == 0 {
			ign = int(1 + pick(3))
		}
		return TOp{Kind: TPut, Key: k, Val: ignVal(ign, v), Ign: ign}
	}
	if kind == TDel {
		end := ""
		if pick(2) == 0 {
			end = genEnd(pick)
		}
		return TOp{Kind: TDel, Key: k, End: end}
	}
	if kind == TRange {
		return TOp{Kind: TRange, Key: genStart(pick), End: genRangeEnd(pick), Opt: genOpt(pick)}
	}
	return TOp{Kind: TGet, Key: k}
}

// genNested puts, with probability 1/3, the nested transaction sub in place of one operation of
// one of the branches then and els (their first nt and ne): at most one nested transaction per
// branch (issues/etcd-txn-check-intervals-sibling). Whether it did.
func genNested(pick func(uint64) uint64, then []TOp, nt int, els []TOp, ne int, sub int) bool {
	if nt+ne == 0 || pick(3) != 0 {
		return false
	}
	i := int(pick(uint64(nt + ne)))
	if i < nt {
		then[i] = TOp{Kind: TTxn, Sub: sub}
	} else {
		els[i-nt] = TOp{Kind: TTxn, Sub: sub}
	}
	return true
}

// genNode is a nested transaction: at most one comparison, two then- and one else-operation (any
// of them none: a nested transaction with no operation is linearizable, as its parent is), with
// the nested transaction sub in one place if nest (genNested).
func genNode(pick func(uint64) uint64, nest bool, sub int) (Node, bool) {
	n := Node{NCmps: int(pick(2)), Cmp0: genCmp(pick), NThen: int(pick(MaxSubThen + 1)),
		NElse: int(pick(MaxSubElse + 1))}
	then := []TOp{genTOp(pick), genTOp(pick)}
	els := []TOp{genTOp(pick)}
	nested := false
	if nest {
		nested = genNested(pick, then, n.NThen, els, n.NElse, sub)
	}
	n.Then0 = then[0]
	n.Then1 = then[1]
	n.Else0 = els[0]
	return n, nested
}

// genMixed is a transaction of any operations of random keys (so that some write a key twice,
// which etcd refuses, and some put with a flag a key a ranged delete deleted): at most one
// comparison, three then- and one else-operation, at least one operation; with probability 1/3 a
// nested transaction Sub0 in one place, which holds Sub1 with probability 1/3 (three levels).
func genMixed(pick func(uint64) uint64) Input {
	in := Input{Kind: KTxn, NCmps: int(pick(2)), Cmp0: genCmp(pick), NThen: int(pick(MaxThen + 1)),
		NElse: int(pick(MaxElse + 1))}
	if in.NThen+in.NElse == 0 {
		// no compare-only transaction (issues/etcd-txn-empty-serializable)
		in.NThen = 1
	}
	then := []TOp{genTOp(pick), genTOp(pick), genTOp(pick)}
	els := []TOp{genTOp(pick)}
	if genNested(pick, then, in.NThen, els, in.NElse, 0) {
		n0, deeper := genNode(pick, true, 1)
		in.Sub0 = n0
		if deeper {
			n1, _ := genNode(pick, false, 0)
			in.Sub1 = n1
		}
	}
	in.Then0 = then[0]
	in.Then1 = then[1]
	in.Then2 = then[2]
	in.Else0 = els[0]
	return in
}

// Gen picks an operation at random (genFrom of random numbers).
func Gen(id int) any {
	return genFrom(primitive.RandomUint64)
}

// ---------------------------------------------------------------------------------------------
// The calls

func vrOf(kv *mvccpb.KeyValue) VR {
	return VR{Val: string(kv.Value), Mod: kv.ModRevision, Ver: kv.Version, Create: kv.CreateRevision}
}

func cmpOf(c Cmp) clientv3.Cmp {
	if c.Kind == CValue {
		return clientv3.Compare(clientv3.Value(c.Key), "=", c.Val)
	}
	if c.Kind == CVersion {
		return clientv3.Compare(clientv3.Version(c.Key), "=", c.Num)
	}
	if c.Kind == CCreate {
		return clientv3.Compare(clientv3.CreateRevision(c.Key), "=", c.Num)
	}
	return clientv3.Compare(clientv3.ModRevision(c.Key), "=", c.Num)
}

func cmpsFor(cmps []Cmp) []clientv3.Cmp {
	out := make([]clientv3.Cmp, 0, len(cmps))
	for _, c := range cmps {
		out = append(out, cmpOf(c))
	}
	return out
}

// rangeOpts is the client's options of a range [key, end) with the options o.
func rangeOpts(end string, o ROpt) []clientv3.OpOption {
	opts := []clientv3.OpOption{}
	if end == FromKey {
		opts = append(opts, clientv3.WithFromKey())
	} else if end != "" {
		opts = append(opts, clientv3.WithRange(end))
	}
	opts = append(opts, clientv3.WithSort(clientv3.SortTarget(o.Target), clientv3.SortOrder(o.Order)))
	if o.Limit > 0 {
		opts = append(opts, clientv3.WithLimit(o.Limit))
	}
	if o.KeysOnly {
		opts = append(opts, clientv3.WithKeysOnly())
	}
	return opts
}

// delOpts is the client's options of a delete of [key, end).
func delOpts(end string) []clientv3.OpOption {
	if end == FromKey {
		return []clientv3.OpOption{clientv3.WithFromKey()}
	}
	if end != "" {
		return []clientv3.OpOption{clientv3.WithRange(end)}
	}
	return []clientv3.OpOption{}
}

// putOpts is the client's options of a put with the flags ign.
func putOpts(ign int) []clientv3.OpOption {
	opts := []clientv3.OpOption{}
	if ign&IgnValue != 0 {
		opts = append(opts, clientv3.WithIgnoreValue())
	}
	if ign&IgnLease != 0 {
		opts = append(opts, clientv3.WithIgnoreLease())
	}
	return opts
}

func opOf(in Input, from int, op TOp) clientv3.Op {
	if op.Kind == TGet {
		return clientv3.OpGet(op.Key)
	}
	if op.Kind == TPut {
		return clientv3.OpPut(op.Key, op.Val, putOpts(op.Ign)...)
	}
	if op.Kind == TDel {
		return clientv3.OpDelete(op.Key, delOpts(op.End)...)
	}
	if op.Kind == TRange {
		return clientv3.OpGet(op.Key, rangeOpts(op.End, op.Opt)...)
	}
	t := nodeTx(in, from, op.Sub)
	return clientv3.OpTxn(cmpsFor(t.cmps), opsOf(in, t.idx, t.then), opsOf(in, t.idx, t.els))
}

func opsOf(in Input, from int, ops []TOp) []clientv3.Op {
	out := make([]clientv3.Op, 0, len(ops))
	for _, op := range ops {
		out = append(out, opOf(in, from, op))
	}
	return out
}

// failOf is the output of a call that returned the error err: a deterministic refusal, or an
// unknown outcome.
func failOf(err error) Output {
	if err == rpctypes.ErrKeyNotFound {
		return Output{Fail: FKeyNotFound}
	}
	if err == rpctypes.ErrDuplicateKey {
		return Output{Fail: FDupKey}
	}
	return Output{Err: true}
}

// Every call below is made in a context with the examples' request timeout
// (etcdstart.RequestTimeout, cancelled after the call), as etcd's clients are used in practice: a
// call that takes longer fails (context.DeadlineExceeded) and the operation is recorded as failed.

// callGet runs a get of key through the client cli: its output.
func callGet(cli *clientv3.Client, key string) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, key)
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	out := Output{Rev: resp.Header.Revision}
	if len(resp.Kvs) > 0 {
		out.Found = true
		out.R = vrOf(resp.Kvs[0])
	}
	return out
}

// kvsFrom is the KVs of a reply's key-values.
func kvsFrom(kvs []*mvccpb.KeyValue) []KV {
	out := make([]KV, 0, len(kvs))
	for _, kv := range kvs {
		out = append(out, KV{Key: string(kv.Key), R: vrOf(kv)})
	}
	return out
}

// callList runs a list of the keys through the client cli: its output.
func callList(cli *clientv3.Client) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, listFrom, clientv3.WithRange(listTo))
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	return withKVs(Output{Rev: resp.Header.Revision}, kvsFrom(resp.Kvs))
}

// callRange runs a range [key, end) with the options o through the client cli: its output.
func callRange(cli *clientv3.Client, key string, end string, o ROpt) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, key, rangeOpts(end, o)...)
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	return withKVs(Output{Rev: resp.Header.Revision, Count: resp.Count, More: resp.More}, kvsFrom(resp.Kvs))
}

// callPut runs a put of key with val and the flags ign through the client cli: its output.
func callPut(cli *clientv3.Client, key string, val string, ign int) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Put(ctx, key, val, putOpts(ign)...)
	cancel()
	if err != nil {
		return failOf(err)
	}
	return Output{Rev: resp.Header.Revision}
}

// callDel runs a delete of key (or [key, end)) through the client cli: its output.
func callDel(cli *clientv3.Client, key string, end string) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Delete(ctx, key, delOpts(end)...)
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	return Output{Rev: resp.Header.Revision, N: resp.Deleted}
}

// txnRes is the results of a transaction's responses, for the transaction t that gave them and
// its verdict ok: one per response, a nested transaction's followed by its own (txnRes of its
// response).
func txnRes(in Input, t tx, ok bool, resps []*etcdserverpb.ResponseOp) []TRes {
	ops := t.els
	if ok {
		ops = t.then
	}
	res := make([]TRes, 0, len(resps))
	for i, r := range resps {
		op := TOp{Kind: TGet}
		if i < len(ops) {
			op = ops[i]
		}
		if op.Kind == TGet {
			rr := r.GetResponseRange()
			x := TRes{Kind: TGet}
			if rr != nil && len(rr.Kvs) > 0 {
				x.Found = true
				x.R = vrOf(rr.Kvs[0])
			}
			res = append(res, x)
		} else if op.Kind == TPut {
			res = append(res, TRes{Kind: TPut})
		} else if op.Kind == TDel {
			x := TRes{Kind: TDel}
			if dr := r.GetResponseDeleteRange(); dr != nil {
				x.N = dr.Deleted
			}
			res = append(res, x)
		} else if op.Kind == TRange {
			x := TRes{Kind: TRange}
			if rr := r.GetResponseRange(); rr != nil {
				x = withTKVs(TRes{Kind: TRange, Count: rr.Count, More: rr.More}, kvsFrom(rr.Kvs))
			}
			res = append(res, x)
		} else {
			sub := nodeTx(in, t.idx, op.Sub)
			x := TRes{Kind: TTxn}
			var nested []*etcdserverpb.ResponseOp
			if rt := r.GetResponseTxn(); rt != nil {
				x.Ok = rt.Succeeded
				nested = rt.Responses
			}
			res = append(res, x)
			res = append(res, txnRes(in, sub, x.Ok, nested)...)
		}
	}
	return res
}

// callTxn runs a transaction through the client cli: its output.
func callTxn(cli *clientv3.Client, in Input) Output {
	t := topTx(in)
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Txn(ctx).If(cmpsFor(t.cmps)...).Then(opsOf(in, t.idx, t.then)...).
		Else(opsOf(in, t.idx, t.els)...).Commit()
	cancel()
	if err != nil {
		return failOf(err)
	}
	return withRes(Output{Rev: resp.Header.Revision, Ok: resp.Succeeded},
		txnRes(in, t, resp.Succeeded, resp.Responses))
}

// call runs one operation through the client cli: its output.
func call(cli *clientv3.Client, in Input) Output {
	if in.Kind == KGet {
		return callGet(cli, in.Key)
	}
	if in.Kind == KList {
		return callList(cli)
	}
	if in.Kind == KRange {
		return callRange(cli, in.Key, in.End, in.Opt)
	}
	if in.Kind == KPut {
		return callPut(cli, in.Key, in.Val, in.Ign)
	}
	if in.Kind == KDel {
		return callDel(cli, in.Key, in.End)
	}
	return callTxn(cli, in)
}

// Call runs one operation through the client cli, without prophecies: the operation of a client
// machine of examples/lib/remote (etcd-dist's kv, examples/etcd/dist/kvremote), where the
// orchestrator's remote.Do makes the prophecy. Its output, Err on an error with an unknown outcome.
func Call(cli *clientv3.Client, input any) any {
	return call(cli, input.(Input))
}

// IsWrite reports whether an operation may write (isWrite): remote's codec retries only the others.
func IsWrite(in Input) bool {
	return isWrite(in)
}

// Apply runs one operation through the client cli, resolving a prophecy with its outcome and,
// for a read, another with the revision it read at (0 otherwise).
func Apply(cli *clientv3.Client, input any) any {
	in := input.(Input)
	p := primitive.NewProph()
	rp := primitive.NewProph()
	out := call(cli, in)
	var rev uint64
	if !out.Err && !isWrite(in) {
		rev = uint64(out.Rev)
	}
	p.ResolveBool(!out.Err)
	rp.ResolveU64(rev)
	return out
}
