// Package txnwork is the KV workload over etcd's KV API, as a library: its RPCs Range (of a key, a
// range or from a key on; sorted, limited, keys only), Put (also with IgnoreValue and IgnoreLease), deletes (of a key, a range, or
// from a key on), each Put and delete with or without PrevKV, and transactions (comparisons of any
// kind and result, of a key, a range or from a key on; up to MaxTxnOps operations
// per branch, nested to any depth) over NKeys keys, every choice uniform (Gen, Call, Apply), and a model
// of etcd's KV for porcupine (Model, the Go form of the Lean model
// Proof/github_com/mit_pdos/etcd_grove/examples/lib/txnwork/TxnModel.lean: robustness's EtcdState,
// a key's value, mod revision, version and create revision, the store's revision), with etcd's
// deterministic refusals (Output.Fail). Moved out of the single-process driver examples/etcd/txnlin
// (2026-11-27), so that the multi-machine example (examples/etcd/dist) imports no driver.
//
// Apply resolves a prophecy with whether the call returned no error (as the retired examples/linkv did), and,
// for a read (a range, a transaction with no write), another with the revision the
// reply was read at. A prophecy has no effect when the program runs.
//
// The requests that trigger the three KV bugs live at the etcd fork's pin are not generated
// (liveBugShape, the one exclusion, removed when the fork pin includes the fixes: #84 work item).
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

// The kinds of operation (Input.Kind): etcd's KV RPCs Range, Put, DeleteRange and Txn (a get of a
// key and a list of every key are ranges).
const (
	KRange = 0
	KPut   = 1
	KDel   = 2
	KTxn   = 3
)

// The targets of a transaction's comparison (Cmp.Kind): a key's value, version, mod revision,
// create revision or lease.
const (
	CValue   = 0
	CVersion = 1
	CMod     = 2
	CCreate  = 3
	CLease   = 4
)

// The results a comparison asks for (Cmp.Result).
const (
	REqual    = 0
	RNotEqual = 1
	RGreater  = 2
	RLess     = 3
)

// The kinds of a transaction's operation (TOp.Kind): etcd's RequestOp's Range, Put, DeleteRange and
// Txn.
const (
	TRange = 0
	TPut   = 1
	TDel   = 2
	TTxn   = 3
)

// A put's flags (Input.Ign, TOp.Ign): IgnoreValue (keep the key's value) and IgnoreLease (keep its
// lease: with no leases in the workload, a plain put that needs the key to exist).
const (
	IgnValue = 1
	IgnLease = 2
)

// The deterministic refusals (Output.Fail), each leaving the store unchanged:
//   - FKeyNotFound: a put with IgnValue or IgnLease of a missing key (ErrKeyNotFound, from the apply);
//   - FDupKey: a transaction writing a key twice in one branch (ErrDuplicateKey, from the gRPC
//     handler's checkIntervals, before it is proposed);
//   - FTooManyOps: a transaction over the deployment's --max-txn-ops (ErrTooManyOps, from the gRPC
//     handler's checkTxnRequest, before checkIntervals): tooManyOps. Part of etcd's semantics, so the
//     model keeps it, though Gen draws no transaction over the limit (each count at most MaxTxnOps,
//     nested ones within the budget left): TestModelRefusals covers it.
const (
	FNone        = 0
	FKeyNotFound = 1
	FDupKey      = 2
	FTooManyOps  = 3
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

// The workload's sizes (Gen's: Full). NKeys keys (keyName); values one of NVals; a transaction's
// comparisons and each of its branches' operations up to MaxTxnOps, the deployment's --max-txn-ops
// (etcd's default, embed.DefaultMaxTxnOps; etcdstart and examples/etcd/dist/server, whose test
// checks it is this); its nested transactions' operations up to MaxNested in all (a bound on the
// request's size, TestRequestSize); comparisons' numbers up to MaxNum; limits up to NKeys.
const (
	NKeys     = 1024
	NVals     = 8
	MaxTxnOps = 128
	MaxNested = 1024
	MaxNum    = 64
)

// Sizes are the generator's bounds (Gen's: Full).
type Sizes struct {
	Keys   int
	Vals   int
	Ops    int
	Cmps   int
	Nested int
	Num    int
}

// Full are Gen's sizes.
func Full() Sizes {
	return Sizes{Keys: NKeys, Vals: NVals, Ops: MaxTxnOps, Cmps: MaxTxnOps, Nested: MaxNested, Num: MaxNum}
}

// A Cmp is a comparison of a transaction: the value (CValue: Val), version, mod revision, create
// revision or lease (Num; 0 for a missing key) of Key (End empty), of every key of [Key, End) or
// from Key on (End FromKey), compared by Result.
type Cmp struct {
	Kind   int
	Result int
	Key    string
	Val    string
	Num    int64
	End    string
}

// An ROpt is a range's options: sorted by Target in Order, at most Limit key-values (none if 0),
// without values if KeysOnly.
type ROpt struct {
	Target   int
	Order    int
	Limit    int64
	KeysOnly bool
}

// A TOp is an operation of a transaction: a range of Key (End empty), [Key, End) or from Key on (End
// FromKey) with the options Opt; a put of Key with Val and the flags Ign; a delete of Key, [Key, End)
// or from Key on; or the nested transaction Input.Subs[Sub].
type TOp struct {
	Kind int
	Key  string
	Val  string
	End  string
	Ign  int
	Opt  ROpt
	Sub  int
}

// A Node is a nested transaction: its comparisons, then- and else-operations.
type Node struct {
	Cmps []Cmp
	Then []TOp
	Else []TOp
}

// An Input is an operation: a range of Key, [Key, End) or from Key on with the options Opt; a put of
// Key with Val (and the flags Ign); a delete of Key, [Key, End) or from Key on (a put or a delete
// WithPrevKV if Prev); or a
// transaction (If(Cmps).Then(Then).Else(Else)) whose nested transactions are Subs, an operation of
// Subs[i] referring only to Subs[j], j > i (nodeTx: nesting ends). Its slices are its own: the
// model never changes them, and a decoded Input shares nothing (kvremote.DecInput).
type Input struct {
	Kind int
	Key  string
	Val  string
	End  string
	Ign  int
	Opt  ROpt
	Cmps []Cmp
	Then []TOp
	Else []TOp
	Subs []Node
	Prev bool
}

// A tx is a transaction's comparisons and branches, and its place: -1 the top, i Input.Subs[i].
type tx struct {
	cmps []Cmp
	then []TOp
	els  []TOp
	idx  int
}

// topTx is an input's transaction.
func topTx(in Input) tx {
	return tx{cmps: in.Cmps, then: in.Then, els: in.Else, idx: -1}
}

// nodeTx is the nested transaction sub of an operation of the transaction at place from: Subs[sub]
// if sub is below from; any other reference is an empty transaction (below every node).
func nodeTx(in Input, from int, sub int) tx {
	if from < sub && sub < len(in.Subs) {
		n := in.Subs[sub]
		return tx{cmps: n.Cmps, then: n.Then, els: n.Else, idx: sub}
	}
	return tx{cmps: []Cmp{}, then: []TOp{}, els: []TOp{}, idx: len(in.Subs)}
}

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

// A TRes is a transaction operation's result: a range's KVs, Count and More, a put's, a delete's
// count N, a nested transaction's verdict Ok (its operations' results follow it in the output).
type TRes struct {
	Kind  int
	N     int64
	Ok    bool
	KVs   []KV
	Count int64
	More  bool
}

// An Output is an operation's result: Err if the call returned an error with an unknown outcome;
// Fail if it returned one of the deterministic refusals; otherwise the reply's revision and, by the
// input's kind, a range's KVs, Count and More, a delete's count N, a transaction's verdict Ok and its
// operations' results Res, in order, each nested transaction's result followed by its operations'
// results; a put's or a delete's previous key-values Prev (with Input.Prev: the key's before a
// put, if it existed; the keys a delete removed, in key order).
type Output struct {
	Err   bool
	Fail  int
	Rev   int64
	N     int64
	Ok    bool
	Res   []TRes
	KVs   []KV
	Count int64
	More  bool
	Prev  []KV
}

// A range [listFrom, listTo) holds every key of the workload (the tests' lists).
const listFrom = "k"
const listTo = "l"

// keyName is the i-th key, k0000 to k1023: in key order.
func keyName(i uint64) string {
	d := []byte{'k', '0', '0', '0', '0'}
	for j := 4; j >= 1; j-- {
		d[j] = byte('0' + i%10)
		i = i / 10
	}
	return string(d)
}

// workloadKeys are the keys Gen picks from (sorted).
func workloadKeys() []string {
	out := make([]string, 0, NKeys)
	for i := uint64(0); i < NKeys; i++ {
		out = append(out, keyName(i))
	}
	return out
}

// valName is the i-th value, v0 to v7.
func valName(i uint64) string {
	return string([]byte{'v', byte('0' + i)})
}

// KeyPrefix is the prefix of every workload key: the keys with it are the range [listFrom, listTo)
// that List lists. The cache workload (examples/etcd/dist/client) watches it.
const KeyPrefix = listFrom

// Keys are the workload's keys (workloadKeys), for another workload checked against Model over the
// same key space (the cache workload's Puts and gets).
func Keys() []string {
	return workloadKeys()
}

// Vals are the workload's values (valName: v0 to v7), for another workload checked against Model over
// the same value space (the cache workload's Puts, whose values must be values of the model's inputs):
// a new slice.
func Vals() []string {
	out := make([]string, 0, NVals)
	for i := uint64(0); i < NVals; i++ {
		out = append(out, valName(i))
	}
	return out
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

// find is the place of k in kvs (sorted): the first entry not below it.
func find(kvs []entry, k string) int {
	lo := 0
	hi := len(kvs)
	for lo < hi {
		mid := lo + (hi-lo)/2
		if kvs[mid].key < k {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

func lookup(kvs []entry, k string) (VR, bool) {
	i := find(kvs, k)
	if i < len(kvs) && kvs[i].key == k {
		return kvs[i].r, true
	}
	return VR{}, false
}

// setKey returns kvs with k's value r (a new slice, sorted).
func setKey(kvs []entry, k string, r VR) []entry {
	i := find(kvs, k)
	out := make([]entry, 0, len(kvs)+1)
	out = append(out, kvs[:i]...)
	out = append(out, entry{key: k, r: r})
	if i < len(kvs) && kvs[i].key == k {
		i++
	}
	return append(out, kvs[i:]...)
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

// holds is a comparison's verdict on the store (etcd's applyCompare): it holds of every key in its
// range; of none (no key there), a value comparison fails whatever the result asked, another
// target is 0.
func holds(kvs []entry, c Cmp) bool {
	found := false
	for _, e := range kvs {
		if inRange(e.key, c.Key, c.End) {
			found = true
			if !holdsVR(e.r, c) {
				return false
			}
		}
	}
	return found || (c.Kind != CValue && holdsVR(VR{}, c))
}

// holdsVR is a comparison's verdict on a key's value r (etcd's compareKV): a lease is 0, as the
// workload attaches none.
func holdsVR(r VR, c Cmp) bool {
	var d int
	if c.Kind == CValue {
		d = cmpStr(r.Val, c.Val)
	} else if c.Kind == CLease {
		d = cmpInt(0, c.Num)
	} else if c.Kind == CVersion {
		d = cmpInt(r.Ver, c.Num)
	} else if c.Kind == CCreate {
		d = cmpInt(r.Create, c.Num)
	} else {
		d = cmpInt(r.Mod, c.Num)
	}
	if c.Result == RNotEqual {
		return d != 0
	}
	if c.Result == RGreater {
		return d > 0
	}
	if c.Result == RLess {
		return d < 0
	}
	return d == 0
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

// sortKVs sorts kvs (in key order) by the target in the order ord, stably (a merge sort).
func sortKVs(kvs []KV, target int, ord int) []KV {
	if len(kvs) <= 1 {
		return kvs
	}
	m := len(kvs) / 2
	a := sortKVs(append([]KV{}, kvs[:m]...), target, ord)
	b := sortKVs(append([]KV{}, kvs[m:]...), target, ord)
	out := make([]KV, 0, len(kvs))
	i, j := 0, 0
	for i < len(a) && j < len(b) {
		c := tgtCmp(b[j], a[i], target)
		if ord == OrderDescend {
			c = -c
		}
		if c < 0 {
			out = append(out, b[j])
			j++
		} else {
			out = append(out, a[i])
			i++
		}
	}
	out = append(out, a[i:]...)
	return append(out, b[j:]...)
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
		out = sortKVs(out, o.Target, ord)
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

// tooManyOps is etcd's checkTxnRequest's count against --max-txn-ops (budget): a transaction's
// count is the most of its comparisons, then- and else-operations (not their sum), which must not
// pass the budget; each nested transaction, at any depth, gets the budget its parent leaves
// (budget less the parent's count), in either branch.
func tooManyOps(in Input, t tx, budget int) bool {
	opc := len(t.cmps)
	if opc < len(t.then) {
		opc = len(t.then)
	}
	if opc < len(t.els) {
		opc = len(t.els)
	}
	if opc > budget {
		return true
	}
	for _, ops := range [][]TOp{t.then, t.els} {
		for _, op := range ops {
			if op.Kind == TTxn && tooManyOps(in, nodeTx(in, t.idx, op.Sub), budget-opc) {
				return true
			}
		}
	}
	return false
}

// A wset is the writes of a transaction's branch, nested transactions' included: the keys put and
// the ranges deleted (key, end).
type wset struct {
	puts    []string
	delKeys []string
	delEnds []string
}

func hasKey(ks []string, k string) bool {
	for _, p := range ks {
		if p == k {
			return true
		}
	}
	return false
}

// covers reads delEnds[i] for each i below len(delKeys): every wset branchOk builds has the two of
// one length (a wset built otherwise must keep them so).
func (w wset) covers(k string) bool {
	if hasKey(w.puts, k) {
		return true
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
		if !hasKey(out.puts, p) {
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
// The rule is symmetric; etcd's checkIntervals at the pin misses a put in a nested transaction
// followed by a delete of the key in a later sibling one (issues/etcd-txn-check-intervals-sibling),
// which liveBugShape excludes.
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
		if op.Kind == TPut {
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
			res = append(res, TRes{Kind: TRange, KVs: all, Count: count, More: more(op.Opt, count)})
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
// results (TxnModel.lean's mStep). A transaction's refusals in etcd's order: too many operations,
// a key written twice (both before it is proposed), a flagged put of a missing key (at the apply).
// Any kind other than KRange, KPut and KDel runs as a transaction, while isWrite counts only KTxn's
// as a possible write: harmless, since Gen draws only the four kinds (a new kind needs both).
func mrun(in Input, st store) (store, Output, []TOp) {
	if in.Kind == KRange {
		all, count := rangeAll(st.kvs, in.Key, in.End, in.Opt)
		return st, Output{Rev: st.rev, KVs: all, Count: count, More: more(in.Opt, count)}, nil
	}
	if in.Kind == KPut {
		if in.Ign != 0 {
			if _, ok := lookup(st.kvs, in.Key); !ok {
				return st, Output{Fail: FKeyNotFound}, nil
			}
		}
		r := st.rev + 1
		return store{kvs: putIgn(st.kvs, r, in.Key, in.Val, in.Ign), rev: r}, Output{Rev: r, Prev: prevOf(in, st.kvs, "")}, nil
	}
	if in.Kind == KDel {
		kvs, n := delRange(st.kvs, in.Key, in.End)
		if n > 0 {
			r := st.rev + 1
			return store{kvs: kvs, rev: r}, Output{Rev: r, N: n, Prev: prevOf(in, st.kvs, in.End)}, nil
		}
		return st, Output{Rev: st.rev, N: 0}, nil
	}
	t := topTx(in)
	if tooManyOps(in, t, MaxTxnOps) {
		return st, Output{Fail: FTooManyOps}, nil
	}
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
	return store{kvs: kvs, rev: rev}, Output{Rev: rev, Ok: ok, Res: res}, ops
}

// prevOf is a put's (end "") or a delete's previous key-values on the store kvs before it: with
// in.Prev, the key-values of its key or range, in key order (etcd's Range before the write); none
// without.
func prevOf(in Input, kvs []entry, end string) []KV {
	if !in.Prev {
		return nil
	}
	all, _ := rangeAll(kvs, in.Key, end, ROpt{})
	return all
}

// mstep is an operation's effect on the store and its output.
func mstep(in Input, st store) (store, Output) {
	st2, o, _ := mrun(in, st)
	return st2, o
}

// txWrites reports whether a transaction has a put or a delete, at any depth.
func txWrites(in Input, t tx) bool {
	for _, ops := range [][]TOp{t.then, t.els} {
		for _, op := range ops {
			if op.Kind == TPut || op.Kind == TDel {
				return true
			}
			if op.Kind == TTxn && txWrites(in, nodeTx(in, t.idx, op.Sub)) {
				return true
			}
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

func kvsEqual(a, b []KV) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !kvEqual(a[i], b[i]) {
			return false
		}
	}
	return true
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
		if o.Target == SortKey {
			if !kvEqual(got[i], all[i]) {
				return false
			}
			continue
		}
		in := false
		for _, kv := range all {
			if kvEqual(kv, got[i]) {
				in = true
				break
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
	if kind == KRange {
		return rangeMatch(in.Opt, a.KVs, a.Count, a.More, b.KVs, b.Count, b.More)
	}
	if kind == KPut {
		return kvsEqual(a.Prev, b.Prev)
	}
	if kind == KDel {
		return a.N == b.N && kvsEqual(a.Prev, b.Prev)
	}
	if a.Ok != b.Ok || len(a.Res) != len(b.Res) || len(ops) != len(b.Res) {
		return false
	}
	for i := range a.Res {
		if !resEqual(ops[i], a.Res[i], b.Res[i]) {
			return false
		}
	}
	return true
}

// resEqual compares a transaction operation's result with the model's, op the operation (only
// the fields its kind answers: a delete's N, a range's as rangeMatch, a nested transaction's
// verdict).
func resEqual(op TOp, x, y TRes) bool {
	if x.Kind != y.Kind {
		return false
	}
	if x.Kind == TDel {
		return x.N == y.N
	}
	if x.Kind == TRange {
		return rangeMatch(op.Opt, x.KVs, x.Count, x.More, y.KVs, y.Count, y.More)
	}
	if x.Kind == TTxn {
		return x.Ok == y.Ok
	}
	return true
}

func inputEqual(a, b Input) bool {
	return cmpInput(a, b) == 0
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
	if c := cmpInt(int64(a.Result), int64(b.Result)); c != 0 {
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
	return cmpInt(a.Num, b.Num)
}

func cmpCmps(a, b []Cmp) int {
	if c := cmpInt(int64(len(a)), int64(len(b))); c != 0 {
		return c
	}
	for i := range a {
		if c := cmpCmp(a[i], b[i]); c != 0 {
			return c
		}
	}
	return 0
}

func cmpTOps(a, b []TOp) int {
	if c := cmpInt(int64(len(a)), int64(len(b))); c != 0 {
		return c
	}
	for i := range a {
		if c := cmpTOp(a[i], b[i]); c != 0 {
			return c
		}
	}
	return 0
}

func cmpNode(a, b Node) int {
	if c := cmpCmps(a.Cmps, b.Cmps); c != 0 {
		return c
	}
	if c := cmpTOps(a.Then, b.Then); c != 0 {
		return c
	}
	return cmpTOps(a.Else, b.Else)
}

// cmpInput is a total order on inputs (field by field, slices by length then element by element;
// 0 exactly when the inputs are equal).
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
	if c := cmpStr(a.End, b.End); c != 0 {
		return c
	}
	if c := cmpInt(int64(a.Ign), int64(b.Ign)); c != 0 {
		return c
	}
	if c := cmpROpt(a.Opt, b.Opt); c != 0 {
		return c
	}
	if c := cmpCmps(a.Cmps, b.Cmps); c != 0 {
		return c
	}
	if c := cmpTOps(a.Then, b.Then); c != 0 {
		return c
	}
	if c := cmpTOps(a.Else, b.Else); c != 0 {
		return c
	}
	if c := cmpInt(int64(len(a.Subs)), int64(len(b.Subs))); c != 0 {
		return c
	}
	for i := range a.Subs {
		if c := cmpNode(a.Subs[i], b.Subs[i]); c != 0 {
			return c
		}
	}
	return cmpBool(a.Prev, b.Prev)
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

// closure adds to s every configuration reachable by pending writes taking effect at a revision
// of at most max: a pending write never lowers the revision, so a configuration above max is
// skipped with every one reachable from it.
func closure(s state, max int64) state {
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
			if st.rev <= max {
				work = append(work, mcfg{st: st, pend: removeAt(c.pend, i)})
			}
		}
	}
	return out
}

// maxRev is the highest revision a configuration may be at to answer out, an answer (not an
// error: Model's Step): one that is not a refusal carries the store's revision after the call,
// which is at least the configuration's; a refusal carries none (any revision: the largest int64).
func maxRev(out Output) int64 {
	if out.Fail != FNone {
		return 1<<63 - 1
	}
	return out.Rev
}

// insertPend returns the pending writes pend (sorted by cmpInput) with in, sorted (a new slice):
// pending writes are a multiset (any may take effect at any later time), so that the order in which
// failed writes were linearized does not make two states differ (porcupine's cache, Model's Equal).
func insertPend(pend []Input, in Input) []Input {
	i := 0
	for i < len(pend) && cmpInput(pend[i], in) < 0 {
		i++
	}
	out := make([]Input, 0, len(pend)+1)
	out = append(out, pend[:i]...)
	out = append(out, in)
	return append(out, pend[i:]...)
}

// step returns the configurations c steps to by (in, out): a call that returned no error took
// effect and answered the model's output; a failed write becomes pending; a failed read does
// nothing.
func step(c mcfg, in Input, out Output) []mcfg {
	if out.Err {
		if isWrite(in) {
			return []mcfg{{st: c.st, pend: insertPend(c.pend, in)}}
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
//
// A state stands for the configurations reachable from its own by pending writes taking effect
// (TxnModel.lean's model state): Step first adds those it needs (closure, only those at a
// revision the answer allows: maxRev), then steps each, so that a state holds no configuration
// only a late effect reaches (a history with p failed writes that never took effect would
// otherwise carry about p! configurations, each a copy of the store, in every state). An error's
// step needs none: a failed write becomes pending, a failed read does nothing.
//
// Why this is the same model as closing every state (accepting exactly the same histories): let
// R(S) be what the configurations S reach by late effects. The model's next state after (in, out)
// is R of the steps of R(S). (1) An error: a failed write's step of a configuration c reached from
// g in S is c with in pending, which g with in pending reaches (in waits); a failed read's is c;
// so R of the steps of S is the same set. (2) An answer: a configuration steps by (in, out) only
// if out is the model's answer, so out's revision is the revision after the call, at least the
// configuration's (a refusal gives no bound: every configuration is kept); late effects never
// lower the revision, so every configuration that can step, and every one on the way to it, is at
// a revision of at most maxRev(out): closure(S, maxRev(out)) holds them all (up to the order of
// the pending writes), and stepping it gives a list whose R is the model's next state. A state is
// thus a list whose R is the eager model's state; the verdict is "the list is not empty", and R of
// a list is empty exactly when the list is. Equal compares lists, so two equal states stand for
// the same set (it may miss that two different lists do, which only costs porcupine a cache hit).
// Proved in Lean (Model.spec, unchanged: Step's verdict and next state are the model's,
// TxnModel.lean's; the argument above is step_lazy_ok, err_complete, ok_complete), and tested:
// TestLazyClosure (20000 random histories against the eager model) and TestDifferential
// (against etcd's robustness model).
//
// A configuration's pending writes are kept sorted (step's insertPend, cmpInput's order; closure's
// removeAt keeps the order): they are a multiset, so two linearizations that failed the same
// writes in different orders reach equal states, which porcupine's cache then explores once (the
// model's sets of configurations are up to the order of the pending writes: CfgEquiv).
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return state{mcfg{st: store{rev: 1}}} },
		Step: func(st, input, output any) (bool, any) {
			in := input.(Input)
			out := output.(Output)
			cs := st.(state)
			if !out.Err {
				cs = closure(cs, maxRev(out))
			}
			next := state{}
			for _, c := range cs {
				for _, d := range step(c, in, out) {
					next = addConfig(next, d)
				}
			}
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
// The workload: every choice uniform

// A gen draws an operation: pick(m) is uniform in [0, m); budget is what the nested transactions'
// operations may still number (Sizes.Nested in all); subs the nested transactions so far.
type gen struct {
	sz     Sizes
	pick   func(m uint64) uint64
	budget int
	subs   []Node
}

func (g *gen) upTo(n int) int {
	return int(g.pick(uint64(n) + 1))
}

func (g *gen) key() string {
	return keyName(g.pick(uint64(g.sz.Keys)))
}

func (g *gen) val() string {
	return valName(g.pick(uint64(g.sz.Vals)))
}

// end is a range end: the key alone, from the key on, or a key (uniform among the three forms;
// the key uniform).
func (g *gen) end() string {
	f := g.pick(3)
	if f == 0 {
		return ""
	}
	if f == 1 {
		return FromKey
	}
	return g.key()
}

// opt is a range's options: target, order, limit (0 to NKeys) and keys-only, each uniform.
func (g *gen) opt() ROpt {
	for {
		o := ROpt{Target: int(g.pick(5)), Order: int(g.pick(3)), Limit: int64(g.upTo(g.sz.Keys)),
			KeysOnly: g.pick(2) == 1}
		if !sortNoneLimit(o) { // the exclusion (liveBugShape): drawn again
			return o
		}
	}
}

// ign is a put's flags (uniform among none, IgnoreValue, IgnoreLease, both) and its value: none
// with IgnoreValue (the value is ignored; etcd refuses one with it).
func (g *gen) ign() (int, string) {
	ign := int(g.pick(4))
	v := g.val()
	if ign&IgnValue != 0 {
		return ign, ""
	}
	return ign, v
}

func (g *gen) cmp() Cmp {
	return Cmp{Kind: int(g.pick(5)), Result: int(g.pick(4)), Key: g.key(), Val: g.val(),
		Num: int64(g.upTo(g.sz.Num)), End: g.end()}
}

func (g *gen) cmps() []Cmp {
	n := g.upTo(g.sz.Cmps)
	out := make([]Cmp, 0, n)
	for i := 0; i < n; i++ {
		out = append(out, g.cmp())
	}
	return out
}

// op is a transaction's operation, its kind uniform among range, put, delete and nested transaction
// (etcd's RequestOp's); a nested transaction's sizes are drawn with the budget nb that etcd leaves
// it (--max-txn-ops less its parent's count, tooManyOps).
func (g *gen) op(nb int) TOp {
	kind := int(g.pick(4))
	if kind == TPut {
		k := g.key()
		ign, v := g.ign()
		return TOp{Kind: TPut, Key: k, Val: v, Ign: ign}
	}
	if kind == TDel {
		return TOp{Kind: TDel, Key: g.key(), End: g.end()}
	}
	if kind == TTxn {
		return TOp{Kind: TTxn, Sub: g.node(nb)}
	}
	return TOp{Kind: TRange, Key: g.key(), End: g.end(), Opt: g.opt()}
}

func (g *gen) ops(n int, nb int) []TOp {
	out := make([]TOp, 0, n)
	for i := 0; i < n; i++ {
		out = append(out, g.op(nb))
	}
	return out
}

func opCount(cmps []Cmp, then []TOp, els []TOp) int {
	n := len(cmps)
	if n < len(then) {
		n = len(then)
	}
	if n < len(els) {
		n = len(els)
	}
	return n
}

// node adds a nested transaction with etcd's budget b (>= 0) and returns its index: its sizes
// uniform within that budget, so that etcd never refuses it for too many operations: comparisons in
// [0, min(Sizes.Cmps, b)], each branch's operations in [0, b], each also at most the nested
// comparisons and operations left (gen.budget, Sizes.Nested in all the request's nested
// transactions: a bound on the request's size, TestRequestSize).
func (g *gen) node(b int) int {
	i := len(g.subs)
	g.subs = append(g.subs, Node{})
	nc := g.left(g.sz.Cmps, b)
	n := g.upTo(nc)
	g.budget -= n
	cmps := make([]Cmp, 0, n)
	for ; n > 0; n-- {
		cmps = append(cmps, g.cmp())
	}
	nt := g.upTo(g.left(b, b))
	g.budget -= nt
	ne := g.upTo(g.left(b, b))
	g.budget -= ne
	nb := b - opCount(cmps, make([]TOp, nt), make([]TOp, ne))
	then := g.ops(nt, nb)
	els := g.ops(ne, nb)
	g.subs[i] = Node{Cmps: cmps, Then: then, Else: els}
	return i
}

// left is the least of x, y and the nested budget left.
func (g *gen) left(x int, y int) int {
	if x > y {
		x = y
	}
	if x > g.budget {
		x = g.budget
	}
	return x
}

// genAny is an operation, every choice uniform: the kind among etcd's KV RPCs Range, Put,
// DeleteRange and Txn; a key among the NKeys; a value among the NVals; a range end (gen.end); a range's
// options (gen.opt); a put's flags; a put's or a delete's PrevKV; a transaction's comparisons (0 to
// Sizes.Cmps; each's target and result uniform, its number 0 to Sizes.Num, its range gen.end), then- and else-operations (0 to Sizes.Ops each;
// gen.op), its nested transactions' sizes within the budget etcd leaves them (gen.node).
func genAny(pick func(uint64) uint64, sz Sizes) Input {
	g := &gen{sz: sz, pick: pick, budget: sz.Nested, subs: []Node{}}
	kind := int(g.pick(4))
	if kind == KRange {
		return Input{Kind: KRange, Key: g.key(), End: g.end(), Opt: g.opt()}
	}
	if kind == KPut {
		k := g.key()
		ign, v := g.ign()
		return Input{Kind: KPut, Key: k, Val: v, Ign: ign, Prev: g.pick(2) == 1}
	}
	if kind == KDel {
		return Input{Kind: KDel, Key: g.key(), End: g.end(), Prev: g.pick(2) == 1}
	}
	cmps := g.cmps()
	nt := g.upTo(sz.Ops)
	ne := g.upTo(sz.Ops)
	for nt+ne == 0 { // the exclusion (liveBugShape): no operation, drawn again
		nt = g.upTo(sz.Ops)
		ne = g.upTo(sz.Ops)
	}
	nb := MaxTxnOps - opCount(cmps, make([]TOp, nt), make([]TOp, ne))
	if nb < 0 {
		nb = 0
	}
	then := g.ops(nt, nb)
	els := g.ops(ne, nb)
	return Input{Kind: KTxn, Cmps: cmps, Then: then, Else: els, Subs: g.subs}
}

// genFrom is the operation Gen picks with the random numbers rnd gives: genAny's, drawn again
// while liveBugShape excludes it. (genAny draws a range's options, and a transaction's operation
// counts, again where they are an excluded shape, so that a transaction of many ranges is not
// almost always drawn again: liveBugShape then holds only of the sibling shape.)
func genFrom(rnd func() uint64, sz Sizes) Input {
	pick := func(m uint64) uint64 { return rnd() % m }
	for {
		in := genAny(pick, sz)
		if !liveBugShape(in) {
			return in
		}
	}
}

// Gen picks an operation at random (genFrom of random numbers, with the Full sizes).
func Gen(id int) any {
	return genFrom(primitive.RandomUint64, Full())
}

// GenLeasing leaves room for leasing's outer transaction. At most 16 operations
// across both branches and their children need at most 32 guard comparisons,
// and the user transaction spends at most 4+8 of MaxTxnOps on any path.
// Send point operations as transactions too. A direct Get may write a lease
// key (an extra revision), and an uncached Put or Delete may commit twice
// (issues/leasing-modify-uncached-once.md).
func GenLeasing() Input {
	sz := Full()
	sz.Ops, sz.Cmps, sz.Nested = 4, 4, 8
	in := genFrom(primitive.RandomUint64, sz)
	// leasing.deleteRangeRPC drops WithPrevKV (issues/leasing-delete-range-drops-prevkv.md).
	in.Prev = false
	if in.Kind == KTxn || in.End != "" {
		return in
	}
	op := TOp{Kind: TRange, Key: in.Key, Opt: in.Opt}
	if in.Kind == KPut {
		op = TOp{Kind: TPut, Key: in.Key, Val: in.Val, Ign: in.Ign}
	} else if in.Kind == KDel {
		op = TOp{Kind: TDel, Key: in.Key}
	}
	return Input{Kind: KTxn, Then: []TOp{op}}
}

// ---------------------------------------------------------------------------------------------
// The one exclusion: the triggers of the three KV bugs live at the etcd fork's pin, removed when
// the fork pin includes the fixes (the #84 work item fixing them in the fork). Then this section
// goes, with its three uses (genFrom's loop, and the two marked "the exclusion" in gen.opt and
// genAny), and TestExcludedTriggers checks the triggers pass at the pin.

// liveBugShape reports whether an input triggers a KV bug live at the etcd fork's pin, unless etcd
// refuses it first for too many operations:
//   - a range sorted by a target other than the key with no order and a limit, anywhere in the
//     request (issues/etcd-range-sort-none-limit: etcd reads only limit+1 keys in key order before
//     sorting them);
//   - a top-level transaction with no operation (issues/etcd-txn-empty-serializable: answered
//     without the read index);
//   - a transaction etcd's checkIntervals accepts that writes a key twice (branchOk refuses it:
//     issues/etcd-txn-check-intervals-sibling, a put in a nested transaction and a delete of the
//     key in a later sibling).
func liveBugShape(in Input) bool {
	if in.Kind == KRange {
		return sortNoneLimit(in.Opt)
	}
	if in.Kind != KTxn {
		return false
	}
	t := topTx(in)
	if tooManyOps(in, t, MaxTxnOps) {
		return false
	}
	if len(t.then)+len(t.els) == 0 {
		return true
	}
	if txHasRange(in, t, sortNoneLimit) {
		return true
	}
	for _, ops := range [][]TOp{t.then, t.els} {
		_, sym := branchOk(in, t.idx, ops)
		_, _, real := etcdIntervals(in, t.idx, ops)
		if real && !sym {
			return true
		}
	}
	return false
}

// sortNoneLimit: a target other than the key, no order, a limit.
func sortNoneLimit(o ROpt) bool {
	return o.Order == OrderNone && o.Target != SortKey && o.Limit > 0
}

// txHasRange reports whether a range of the transaction, at any depth, has options f holds of.
func txHasRange(in Input, t tx, f func(ROpt) bool) bool {
	for _, ops := range [][]TOp{t.then, t.els} {
		for _, op := range ops {
			if op.Kind == TRange && f(op.Opt) {
				return true
			}
			if op.Kind == TTxn && txHasRange(in, nodeTx(in, t.idx, op.Sub), f) {
				return true
			}
		}
	}
	return false
}

// etcdIntervals is etcd's checkIntervals at the pin (server/etcdserver/api/v3rpc/key.go) on a
// branch: this level's deletes first; each nested transaction's puts checked against the puts and
// deletes so far (its else-puts may repeat its then-puts), then its deletes added; then this
// level's puts. The puts and deletes, and whether it accepts.
func etcdIntervals(in Input, from int, ops []TOp) ([]string, wset, bool) {
	dels := wset{}
	for _, op := range ops {
		if op.Kind == TDel {
			dels.delKeys = append(dels.delKeys, op.Key)
			dels.delEnds = append(dels.delEnds, op.End)
		}
	}
	puts := []string{}
	for _, op := range ops {
		if op.Kind != TTxn {
			continue
		}
		t := nodeTx(in, from, op.Sub)
		pt, dt, ok1 := etcdIntervals(in, t.idx, t.then)
		if !ok1 {
			return nil, dels, false
		}
		pe, de, ok2 := etcdIntervals(in, t.idx, t.els)
		if !ok2 {
			return nil, dels, false
		}
		for _, k := range pt {
			if hasKey(puts, k) || dels.covers(k) {
				return nil, dels, false
			}
			puts = append(puts, k)
		}
		for _, k := range pe {
			if hasKey(puts, k) && !hasKey(pt, k) {
				return nil, dels, false
			}
			if dels.covers(k) {
				return nil, dels, false
			}
			puts = append(puts, k)
		}
		dels = union(dels, wset{delKeys: dt.delKeys, delEnds: dt.delEnds})
		dels = union(dels, wset{delKeys: de.delKeys, delEnds: de.delEnds})
	}
	for _, op := range ops {
		if op.Kind != TPut {
			continue
		}
		if hasKey(puts, op.Key) || dels.covers(op.Key) {
			return nil, dels, false
		}
		puts = append(puts, op.Key)
	}
	return puts, dels, true
}

// ---------------------------------------------------------------------------------------------
// The calls

func vrOf(kv *mvccpb.KeyValue) VR {
	return VR{Val: string(kv.Value), Mod: kv.ModRevision, Ver: kv.Version, Create: kv.CreateRevision}
}

func resultOp(r int) string {
	if r == RNotEqual {
		return "!="
	}
	if r == RGreater {
		return ">"
	}
	if r == RLess {
		return "<"
	}
	return "="
}

func cmpOf(c Cmp) clientv3.Cmp {
	op := resultOp(c.Result)
	var cmp clientv3.Cmp
	if c.Kind == CValue {
		cmp = clientv3.Compare(clientv3.Value(c.Key), op, c.Val)
	} else if c.Kind == CVersion {
		cmp = clientv3.Compare(clientv3.Version(c.Key), op, c.Num)
	} else if c.Kind == CCreate {
		cmp = clientv3.Compare(clientv3.CreateRevision(c.Key), op, c.Num)
	} else if c.Kind == CLease {
		cmp = clientv3.Compare(clientv3.LeaseValue(c.Key), op, c.Num)
	} else {
		cmp = clientv3.Compare(clientv3.ModRevision(c.Key), op, c.Num)
	}
	if c.End != "" {
		return cmp.WithRange(c.End)
	}
	return cmp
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
	if err == rpctypes.ErrTooManyOps {
		return Output{Fail: FTooManyOps}
	}
	return Output{Err: true}
}

// Every call below is made in a context with the examples' request timeout
// (etcdstart.RequestTimeout, cancelled after the call), as etcd's clients are used in practice: a
// call that takes longer fails (context.DeadlineExceeded) and the operation is recorded as failed.

// kvsFrom is the KVs of a reply's key-values.
func kvsFrom(kvs []*mvccpb.KeyValue) []KV {
	out := make([]KV, 0, len(kvs))
	for _, kv := range kvs {
		out = append(out, KV{Key: string(kv.Key), R: vrOf(kv)})
	}
	return out
}

// callRange runs a range [key, end) with the options o through the client cli: its output.
func callRange(cli *clientv3.Client, key string, end string, o ROpt) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, key, rangeOpts(end, o)...)
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	return Output{Rev: resp.Header.Revision, KVs: kvsFrom(resp.Kvs), Count: resp.Count, More: resp.More}
}

// prevOpts is the client's options of a put or a delete with PrevKV if prev.
func prevOpts(opts []clientv3.OpOption, prev bool) []clientv3.OpOption {
	if prev {
		return append(opts, clientv3.WithPrevKV())
	}
	return opts
}

// callPut runs a put of key with val, the flags ign and PrevKV if prev through the client cli: its
// output (the previous key-value only if prev).
func callPut(cli *clientv3.Client, key string, val string, ign int, prev bool) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Put(ctx, key, val, prevOpts(putOpts(ign), prev)...)
	cancel()
	if err != nil {
		return failOf(err)
	}
	out := Output{Rev: resp.Header.Revision}
	if prev && resp.PrevKv != nil {
		out.Prev = kvsFrom([]*mvccpb.KeyValue{resp.PrevKv})
	}
	return out
}

// callDel runs a delete of key (or [key, end)), with PrevKV if prev, through the client cli: its
// output (the previous key-values only if prev).
func callDel(cli *clientv3.Client, key string, end string, prev bool) Output {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Delete(ctx, key, prevOpts(delOpts(end), prev)...)
	cancel()
	if err != nil {
		return Output{Err: true}
	}
	out := Output{Rev: resp.Header.Revision, N: resp.Deleted}
	if prev {
		out.Prev = kvsFrom(resp.PrevKvs)
	}
	return out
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
		op := TOp{Kind: TRange}
		if i < len(ops) {
			op = ops[i]
		}
		if op.Kind == TPut {
			res = append(res, TRes{Kind: TPut})
		} else if op.Kind == TDel {
			x := TRes{Kind: TDel}
			if dr := r.GetResponseDeleteRange(); dr != nil {
				x.N = dr.Deleted
			}
			res = append(res, x)
		} else if op.Kind == TRange {
			x := TRes{Kind: TRange, KVs: []KV{}}
			if rr := r.GetResponseRange(); rr != nil {
				x = TRes{Kind: TRange, KVs: kvsFrom(rr.Kvs), Count: rr.Count, More: rr.More}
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
	return Output{Rev: resp.Header.Revision, Ok: resp.Succeeded, Res: txnRes(in, t, resp.Succeeded, resp.Responses)}
}

// call runs one operation through the client cli: its output.
func call(cli *clientv3.Client, in Input) Output {
	if in.Kind == KRange {
		return callRange(cli, in.Key, in.End, in.Opt)
	}
	if in.Kind == KPut {
		return callPut(cli, in.Key, in.Val, in.Ign, in.Prev)
	}
	if in.Kind == KDel {
		return callDel(cli, in.Key, in.End, in.Prev)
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
