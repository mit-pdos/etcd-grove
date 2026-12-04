package etcdapi

import "github.com/anishathalye/porcupine"

// The operations a transaction runs. A key operation acts on the top-level bucket named Bucket;
// opHash and opSnapshot read the whole database; opCreateBucket and opDeleteBucket act on the root.
// Each is one of etcd's uses of bbolt (etcdapi.go lists where etcd makes it).
const (
	opGet          byte = iota // tx.Bucket(Bucket).Get(Key)
	opRange                    // etcd's unsafeRange(b.Cursor(), Key, End, Limit): Seek(Key), then Next
	opUpTo                     // etcd's hashBucketUpToKey: b.Cursor()'s First, then Next, up to Key (included)
	opForEach                  // etcd's unsafeForEach: b.ForEach, every entry of the bucket
	opHash                     // etcd's backend.Hash: the root's cursor (tx.Cursor) First, then Next; tx.Bucket of each name; its ForEach
	opSnapshot                 // etcd's Snapshot: tx.WriteTo into a file, bolt.Open of the file, read as opHash (read-only transactions only)
	opPut                      // etcd's unsafePut: tx.Bucket(Bucket).Put(Key, Val)
	opDelete                   // etcd's UnsafeDelete: tx.Bucket(Bucket).Delete(Key)
	opCreateBucket             // etcd's UnsafeCreateBucket: tx.CreateBucketIfNotExists(Bucket)
	opDeleteBucket             // etcd's UnsafeDeleteBucket: tx.DeleteBucket(Bucket)
)

// Op is one operation of a transaction.
type Op struct {
	Kind   byte
	Bucket string // the top-level bucket's name
	Key    string // the key; a range's start; opUpTo's last key
	Val    string // the value opPut writes (never empty)
	End    string // a range's end (excluded); empty: the range is Key alone
	Limit  uint64 // a range's limit on the entries it returns; 0: none
}

// writes says whether operations of kind k write (only a writable transaction runs them).
func writes(k byte) bool {
	return k == opPut || k == opDelete || k == opCreateBucket || k == opDeleteBucket
}

// The result codes.
const (
	codeOK       byte = iota
	codeNoBucket      // a key operation's bucket does not exist (etcd's backend never asks for one that may not)
	codeErr           // the operation failed with an error of the environment (a snapshot's file, Begin, Commit): an unknown outcome
	codeBad           // the operation is not one the transaction may run (never sent; the model never answers it)
)

// Pair is a bucket's entry: a key and its value.
type Pair struct {
	Key string
	Val string
}

// Bkt is a top-level bucket as a whole-database read gives it: its name and its entries in key order.
type Bkt struct {
	Name  string
	Pairs []Pair
}

// Result is an operation's result: its code; for opGet, whether the key holds a value and the value;
// for opDeleteBucket, whether the bucket existed (Found); for a range, opUpTo and opForEach, the
// entries in key order; for opHash and opSnapshot, every bucket in name order.
type Result struct {
	Code  byte
	Found bool
	Val   string
	Pairs []Pair
	Dump  []Bkt
}

// How a transaction ran (Txn.How; the model ignores it).
const (
	howOneShot byte = iota // Begin, the operations, Commit or Rollback: one round trip (etcd's batchTx and readTx)
	howView                // db.View: one round trip (etcd's Hash)
	howShared              // Begin(false), the operations on concurrent goroutines, Rollback: one round trip (etcd's shared readTx)
	howSession             // Begin, then each operation and the end a round trip of their own
	howDefrag              // a defragmentation: read-only, with no operation (it changes no data)
)

// Txn is a porcupine operation's input: a transaction, read-write (Writable) or read-only, its
// operations in order, and whether it ends by Commit (only a writable one may; else by Rollback).
type Txn struct {
	Writable bool
	Ops      []Op
	Commit   bool
	How      byte
}

// Outcome is a porcupine operation's output: whether the client knows what happened (Known); if so,
// each operation's result. A transaction whose end was not answered with success, or one of whose
// operations failed (codeErr), has an unknown outcome: it may or may not have committed.
type Outcome struct {
	Known   bool
	Results []Result
}

// state is the model's database: its top-level buckets, each a map from keys to values. A state is
// never changed once made: an update makes a new one, sharing the buckets it does not change.
type state map[string]map[string]string

// copyState is a fresh state with s's buckets (shared).
func copyState(s state) state {
	c := state{}
	for k, b := range s {
		c[k] = b
	}
	return c
}

// copyBucket is a fresh bucket with b's entries.
func copyBucket(b map[string]string) map[string]string {
	c := map[string]string{}
	for k, v := range b {
		c[k] = v
	}
	return c
}

// sortStrings sorts xs in increasing order (bbolt's order: bytewise).
func sortStrings(xs []string) {
	for i := 1; i < len(xs); i++ {
		for j := i; j > 0 && xs[j] < xs[j-1]; j-- {
			xs[j], xs[j-1] = xs[j-1], xs[j]
		}
	}
}

// pairs is b's entries in key order.
func pairs(b map[string]string) []Pair {
	var ks []string
	for k := range b {
		ks = append(ks, k)
	}
	sortStrings(ks)
	var ps []Pair
	for _, k := range ks {
		ps = append(ps, Pair{Key: k, Val: b[k]})
	}
	return ps
}

// dump is every bucket of s in name order, each with its entries.
func dump(s state) []Bkt {
	var names []string
	for k := range s {
		names = append(names, k)
	}
	sortStrings(names)
	var bs []Bkt
	for _, n := range names {
		bs = append(bs, Bkt{Name: n, Pairs: pairs(s[n])})
	}
	return bs
}

// stateOf is the state whose dump is bs (a whole-database read's result).
func stateOf(bs []Bkt) state {
	s := state{}
	for _, b := range bs {
		m := map[string]string{}
		for _, p := range b.Pairs {
			m[p.Key] = p.Val
		}
		s[b.Name] = m
	}
	return s
}

// rangeOf is what etcd's unsafeRange returns from b: the entries from op.Key below op.End, at most
// op.Limit of them (if not 0); with no End, the entry of op.Key alone, if there is one.
func rangeOf(b map[string]string, op Op) []Pair {
	var ps []Pair
	for _, p := range pairs(b) {
		if p.Key < op.Key {
			continue
		}
		if op.End == "" && p.Key != op.Key || op.End != "" && p.Key >= op.End {
			break
		}
		ps = append(ps, p)
		if op.End == "" || uint64(len(ps)) == op.Limit {
			break
		}
	}
	return ps
}

// upTo is what opUpTo returns from b: its entries in key order up to op.Key, included (all of them
// if op.Key is not a key of b).
func upTo(b map[string]string, op Op) []Pair {
	var ps []Pair
	for _, p := range pairs(b) {
		ps = append(ps, p)
		if p.Key == op.Key {
			break
		}
	}
	return ps
}

// apply is the result of op in a transaction (writable or not) whose database is s, and the
// database after it.
func apply(s state, writable bool, op Op) (state, Result) {
	if writes(op.Kind) && !writable || op.Kind == opSnapshot && writable {
		return s, Result{Code: codeBad}
	}
	b, ok := s[op.Bucket]
	switch op.Kind {
	case opHash, opSnapshot:
		return s, Result{Dump: dump(s)}
	case opCreateBucket:
		if ok {
			return s, Result{}
		}
		c := copyState(s)
		c[op.Bucket] = map[string]string{}
		return c, Result{}
	case opDeleteBucket:
		if !ok {
			return s, Result{}
		}
		c := copyState(s)
		delete(c, op.Bucket)
		return c, Result{Found: true}
	}
	if !ok {
		return s, Result{Code: codeNoBucket}
	}
	switch op.Kind {
	case opGet:
		v, found := b[op.Key]
		return s, Result{Found: found, Val: v}
	case opRange:
		return s, Result{Pairs: rangeOf(b, op)}
	case opUpTo:
		return s, Result{Pairs: upTo(b, op)}
	case opForEach:
		return s, Result{Pairs: pairs(b)}
	case opPut:
		nb := copyBucket(b)
		nb[op.Key] = op.Val
		c := copyState(s)
		c[op.Bucket] = nb
		return c, Result{}
	case opDelete:
		nb := copyBucket(b)
		delete(nb, op.Key)
		c := copyState(s)
		c[op.Bucket] = nb
		return c, Result{}
	}
	return s, Result{Code: codeBad}
}

// runTxn is what txn does to the database s: each operation's result, and the database after the
// transaction (s itself unless it is writable and commits).
func runTxn(s state, txn Txn) (state, []Result) {
	cur := s
	var rs []Result
	for _, op := range txn.Ops {
		next, r := apply(cur, txn.Writable, op)
		cur = next
		rs = append(rs, r)
	}
	if txn.Writable && txn.Commit {
		return cur, rs
	}
	return s, rs
}

func samePairs(a, b []Pair) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func sameDump(a, b []Bkt) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Name != b[i].Name || !samePairs(a[i].Pairs, b[i].Pairs) {
			return false
		}
	}
	return true
}

func sameResult(a, b Result) bool {
	return a.Code == b.Code && a.Found == b.Found && a.Val == b.Val && samePairs(a.Pairs, b.Pairs) &&
		sameDump(a.Dump, b.Dump)
}

func sameResults(a, b []Result) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !sameResult(a[i], b[i]) {
			return false
		}
	}
	return true
}

func sameBucket(a, b map[string]string) bool {
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		w, ok := b[k]
		if !ok || v != w {
			return false
		}
	}
	return true
}

func sameState(a, b state) bool {
	if len(a) != len(b) {
		return false
	}
	for k, x := range a {
		y, ok := b[k]
		if !ok || !sameBucket(x, y) {
			return false
		}
	}
	return true
}

// hashString is the FNV-1a hash of s.
func hashString(s string) uint64 {
	h := uint64(14695981039346656037)
	for i := 0; i < len(s); i++ {
		h = (h ^ uint64(s[i])) * 1099511628211
	}
	return h
}

// hashState is an order-independent hash of s: equal states (sameState) hash alike.
func hashState(s state) uint64 {
	h := uint64(0)
	for n, b := range s {
		hb := hashString(n)
		for k, v := range b {
			hb = hb ^ (hashString(k)*31 + hashString(v))
		}
		h = h ^ (hb*37 + 1)
	}
	return h
}

// modelFrom is bbolt's sequential specification, as a porcupine model whose operations are whole
// transactions: the state is the database (its top-level buckets; start: the database the previous
// round's audit read); a transaction runs its operations in order (runTxn) and, if it is writable and
// commits, its writes take effect at once. Its outcome, if known, must be the results runTxn gives;
// an unknown outcome may be anything, and the transaction takes effect if it is writable and was sent
// its Commit (if it did not commit after all, porcupine can put it after every other operation: its
// interval has no end).
//
// Since porcupine checks that the history is linearizable against this model, a history it accepts
// is strictly serializable: every transaction takes effect at one point within its interval (a
// read-only one sees one moment's database, its snapshot included), in an order consistent with
// real time, and every acknowledged commit stays, through the server's crashes and defragmentations.
func modelFrom(start state) porcupine.Model {
	return porcupine.Model{
		Init: func() any { return start },
		Step: func(st, input, output any) (bool, any) {
			s := st.(state)
			txn := input.(Txn)
			out := output.(Outcome)
			next, rs := runTxn(s, txn)
			if !out.Known {
				return true, next
			}
			return sameResults(rs, out.Results), next
		},
		Equal: func(a, b any) bool { return sameState(a.(state), b.(state)) },
		Hash:  func(st any) uint64 { return hashState(st.(state)) },
	}
}
