package netscw

import "github.com/anishathalye/porcupine"

// The operations a transaction runs, each on the bucket at a path of bucket names from the root
// (Op.Path: empty for the root, whose entries are the top-level buckets).
const (
	opGet             byte = iota // Get(Key)
	opPut                         // Put(Key, Val)
	opDelete                      // Delete(Key)
	opCondPut                     // if Get(Key) is Expect (absent if !ExpectFound), Put(Key, Val)
	opScan                        // a cursor's range scan: the entries from Key up to Hi (if HasHi), forward or in Reverse
	opCreateBucket                // CreateBucket(Key)
	opCreateIfMissing             // CreateBucketIfNotExists(Key)
	opDeleteBucket                // DeleteBucket(Key)
	opDump                        // every entry below the bucket, by ForEach (nested buckets recursively)
)

// Op is one operation of a transaction.
type Op struct {
	Kind        byte
	Path        []string // the bucket's path from the root (no element for the root)
	Key         string   // the key, the bucket's name, or a scan's lower bound
	Val         string   // the value Put or CondPut writes
	Expect      string   // CondPut's expected value, if ExpectFound
	ExpectFound bool     // CondPut: the key must hold Expect (else: the key must hold no value)
	Hi          string   // a scan's upper bound (excluded), if HasHi
	HasHi       bool
	Reverse     bool // a scan from the top down
}

// The result codes: an operation's error, as bbolt names it (bbolt's errors package), or
// codeNoBucket (the operation's path names no bucket) or codeOther (any other error: the model
// never answers it, so a run that gets one panics).
const (
	codeOK byte = iota
	codeNoBucket
	codeTxNotWritable
	codeKeyRequired
	codeIncompatibleValue
	codeBucketExists
	codeBucketNotFound
	codeBucketNameRequired
	codeOther
)

// Pair is an entry a scan visits: a key and its value, or a nested bucket's name.
type Pair struct {
	Key    string
	Bucket bool
	Val    string
}

// Entry is an entry a dump visits: its bucket's path below the dumped bucket, and the entry.
type Entry struct {
	Path []string
	Pair Pair
}

// Result is an operation's result: its code; for Get, whether the key holds a value and the value;
// for CondPut, whether it wrote (Found); for a scan, the entries in the scan's order; for a dump, the
// entries below the bucket, each bucket's in key order, a nested bucket's after its own entry.
type Result struct {
	Code  byte
	Found bool
	Val   string
	Pairs []Pair
	Dump  []Entry
}

// Txn is a porcupine operation's input: a transaction, read-write (Writable) or read-only, its
// operations in order, and whether it ends by Commit (else by Rollback). An Update is a writable
// transaction that commits, a View a read-only one that rolls back. Session says how it ran (a
// session: Begin, each operation and the end a round trip of their own); the model ignores it.
type Txn struct {
	Writable bool
	Ops      []Op
	Commit   bool
	Session  bool
}

// Outcome is a porcupine operation's output: whether the client knows what happened (Known); if so,
// each operation's result and the end's (the code of Commit, or of Rollback). A transaction whose
// end was not answered with success has an unknown outcome: it may or may not have committed.
type Outcome struct {
	Known   bool
	Results []Result
	End     byte
}

// tree is the model's database: the values and the nested buckets of a bucket (of the root: the
// top-level buckets; the root has no values). A name is a key of one of the maps at most. A tree is
// never changed once made: an update makes a new one, sharing what it does not change.
type tree struct {
	vals map[string]string
	kids map[string]*tree
}

func emptyTree() *tree {
	return &tree{vals: map[string]string{}, kids: map[string]*tree{}}
}

// copyTree is a fresh tree with t's entries (the nested buckets shared).
func copyTree(t *tree) *tree {
	c := emptyTree()
	for k, v := range t.vals {
		c.vals[k] = v
	}
	for k, b := range t.kids {
		c.kids[k] = b
	}
	return c
}

// lookup is the bucket at path below t, if there is one.
func lookup(t *tree, path []string) (*tree, bool) {
	cur := t
	for _, name := range path {
		b, ok := cur.kids[name]
		if !ok {
			return nil, false
		}
		cur = b
	}
	return cur, true
}

// replace is t with the bucket at path (which exists) replaced by b.
func replace(t *tree, path []string, b *tree) *tree {
	if len(path) == 0 {
		return b
	}
	c := copyTree(t)
	c.kids[path[0]] = replace(t.kids[path[0]], path[1:], b)
	return c
}

// sortedNames is the names of t's entries in increasing order (bbolt's: bytewise).
func sortedNames(t *tree) []string {
	var names []string
	for k := range t.vals {
		names = append(names, k)
	}
	for k := range t.kids {
		names = append(names, k)
	}
	for i := 1; i < len(names); i++ {
		for j := i; j > 0 && names[j] < names[j-1]; j-- {
			names[j], names[j-1] = names[j-1], names[j]
		}
	}
	return names
}

// scan is the entries of b a scan from lo up to hi (excluded, if hasHi) visits.
func scan(b *tree, op Op) []Pair {
	var in []Pair
	for _, k := range sortedNames(b) {
		if k >= op.Key && (!op.HasHi || k < op.Hi) {
			_, isBucket := b.kids[k]
			in = append(in, Pair{Key: k, Bucket: isBucket, Val: b.vals[k]})
		}
	}
	if !op.Reverse {
		return in
	}
	var out []Pair
	for i := len(in) - 1; i >= 0; i-- {
		out = append(out, in[i])
	}
	return out
}

// onKey says whether operations of kind k act on a key (the root has none: only buckets).
func onKey(k byte) bool {
	return k == opGet || k == opPut || k == opDelete || k == opCondPut
}

// dump is the entries below b (path: b's path below the dumped bucket), in a dump's order.
func dump(b *tree, path []string) []Entry {
	var es []Entry
	for _, k := range sortedNames(b) {
		kid, isBucket := b.kids[k]
		es = append(es, Entry{Path: path, Pair: Pair{Key: k, Bucket: isBucket, Val: b.vals[k]}})
		if isBucket {
			sub := append(append([]string{}, path...), k)
			es = append(es, dump(kid, sub)...)
		}
	}
	return es
}

// treeOf is the tree whose dump is es (a dump's result).
func treeOf(es []Entry) *tree {
	t := emptyTree()
	for _, e := range es {
		b, ok := lookup(t, e.Path)
		if !ok {
			continue
		}
		nb := copyTree(b)
		if e.Pair.Bucket {
			nb.kids[e.Pair.Key] = emptyTree()
		} else {
			nb.vals[e.Pair.Key] = e.Pair.Val
		}
		t = replace(t, e.Path, nb)
	}
	return t
}

// apply is the result of op in a transaction (writable or not) whose database is t, and the
// database after it: bbolt's checks, in bbolt's order.
func apply(t *tree, writable bool, op Op) (*tree, Result) {
	b, ok := lookup(t, op.Path)
	if !ok || (len(op.Path) == 0 && onKey(op.Kind)) {
		return t, Result{Code: codeNoBucket}
	}
	_, isBucket := b.kids[op.Key]
	v, isVal := b.vals[op.Key]
	switch op.Kind {
	case opGet:
		return t, Result{Found: isVal, Val: v}
	case opScan:
		return t, Result{Pairs: scan(b, op)}
	case opDump:
		return t, Result{Dump: dump(b, nil)}
	case opCondPut:
		if isVal != op.ExpectFound || (isVal && v != op.Expect) {
			return t, Result{}
		}
		t2, r := apply(t, writable, Op{Kind: opPut, Path: op.Path, Key: op.Key, Val: op.Val})
		r.Found = r.Code == codeOK
		return t2, r
	}
	if !writable {
		return t, Result{Code: codeTxNotWritable}
	}
	nb := copyTree(b)
	switch op.Kind {
	case opPut:
		if op.Key == "" {
			return t, Result{Code: codeKeyRequired}
		}
		if isBucket {
			return t, Result{Code: codeIncompatibleValue}
		}
		nb.vals[op.Key] = op.Val
	case opDelete:
		if isBucket {
			return t, Result{Code: codeIncompatibleValue}
		}
		delete(nb.vals, op.Key)
	case opCreateBucket, opCreateIfMissing:
		if op.Key == "" {
			return t, Result{Code: codeBucketNameRequired}
		}
		if isVal {
			return t, Result{Code: codeIncompatibleValue}
		}
		if isBucket && op.Kind == opCreateBucket {
			return t, Result{Code: codeBucketExists}
		}
		if isBucket {
			return t, Result{}
		}
		nb.kids[op.Key] = emptyTree()
	case opDeleteBucket:
		if isVal {
			return t, Result{Code: codeIncompatibleValue}
		}
		if !isBucket {
			return t, Result{Code: codeBucketNotFound}
		}
		delete(nb.kids, op.Key)
	}
	return replace(t, op.Path, nb), Result{}
}

// runTxn is what txn does to the database t: each operation's result, the end's code, and the
// database after the transaction (t itself unless it commits). A read-only transaction's Commit
// fails with bbolt's ErrTxNotWritable (the server then rolls it back).
func runTxn(t *tree, txn Txn) (*tree, []Result, byte) {
	cur := t
	var rs []Result
	for _, op := range txn.Ops {
		next, r := apply(cur, txn.Writable, op)
		cur = next
		rs = append(rs, r)
	}
	if !txn.Commit {
		return t, rs, codeOK
	}
	if !txn.Writable {
		return t, rs, codeTxNotWritable
	}
	return cur, rs, codeOK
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

func samePath(a, b []string) bool {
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

func sameDump(a, b []Entry) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !samePath(a[i].Path, b[i].Path) || a[i].Pair != b[i].Pair {
			return false
		}
	}
	return true
}

func sameResult(a, b Result) bool {
	return a.Code == b.Code && a.Found == b.Found && a.Val == b.Val && samePairs(a.Pairs, b.Pairs) &&
		sameDump(a.Dump, b.Dump)
}

// allowed says whether got is a result bbolt may give for op where the model gives want: want
// itself, or, for DeleteBucket of the empty name (no bucket has it), ErrIncompatibleValue in place
// of ErrBucketNotFound, which bbolt answers when its cursor's seek of "" finds no entry (an empty
// bucket, or one whose first leaf the transaction emptied: nonissues/bbolt-deletebucket-empty-name.md;
// bbolt's frozen Tx.DeleteBucket spec allows both).
func allowed(op Op, want, got Result) bool {
	if op.Kind == opDeleteBucket && op.Key == "" && want.Code == codeBucketNotFound {
		return sameResult(want, got) || sameResult(Result{Code: codeIncompatibleValue}, got)
	}
	return sameResult(want, got)
}

// allowedResults says whether got are results bbolt may give for ops where the model gives want.
func allowedResults(ops []Op, want, got []Result) bool {
	if len(want) != len(got) || len(ops) != len(want) {
		return false
	}
	for i := range want {
		if !allowed(ops[i], want[i], got[i]) {
			return false
		}
	}
	return true
}

func sameTree(a, b *tree) bool {
	if len(a.vals) != len(b.vals) || len(a.kids) != len(b.kids) {
		return false
	}
	for k, v := range a.vals {
		w, ok := b.vals[k]
		if !ok || v != w {
			return false
		}
	}
	for k, x := range a.kids {
		y, ok := b.kids[k]
		if !ok || !sameTree(x, y) {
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

// hashTree is an order-independent hash of t: equal trees (sameTree) hash alike.
func hashTree(t *tree) uint64 {
	h := uint64(0)
	for k, v := range t.vals {
		h = h ^ (hashString(k)*31 + hashString(v))
	}
	for k, b := range t.kids {
		h = h ^ (hashString(k)*37 + hashTree(b) + 1)
	}
	return h
}

// modelFrom is bbolt's sequential specification, as a porcupine model whose operations are whole
// transactions: the state is the database (a tree of buckets, start at first: the database the
// previous round's audit read); a transaction runs
// its operations in order (runTxn) and, if it commits, its writes take effect at once. Its outcome,
// if known, must be the results and end runTxn gives; an unknown outcome may be anything, and the
// transaction takes effect if it was sent its Commit (if it did not commit after all, porcupine
// can put it after every other operation: its interval has no end).
//
// Since porcupine checks that the history is linearizable against this model, a history it accepts
// is strictly serializable: every transaction takes effect at one point within its interval (a
// read-only one sees one moment's database), in an order consistent with real time, and every
// acknowledged commit stays, through the server's crashes.
func modelFrom(start *tree) porcupine.Model {
	return porcupine.Model{
		Init: func() any { return start },
		Step: func(state, input, output any) (bool, any) {
			t := state.(*tree)
			txn := input.(Txn)
			out := output.(Outcome)
			next, rs, end := runTxn(t, txn)
			if !out.Known {
				return true, next
			}
			return allowedResults(txn.Ops, rs, out.Results) && end == out.End, next
		},
		Equal: func(a, b any) bool { return sameTree(a.(*tree), b.(*tree)) },
		Hash:  func(state any) uint64 { return hashTree(state.(*tree)) },
	}
}
