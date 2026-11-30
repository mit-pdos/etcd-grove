// Package check is a transcription into Go of Antithesis's TLA+ model of hashicorp/raft
// (`antithesis-fm/spec/HashicorpRaft.tla`, M) and of its trace binding
// (`antithesis-fm/spec/RaftBinding.tla`, B, with the operators of
// `antithesis-fm/tracekit/tla/TraceKit.tla` it uses), vendored under
// third_party/hashicorp-raft-formalized/spec/. It checks a stream of reports (their tracer's, the
// `stable.set`/`log.store`/`rpc.send`/... events of `antithesis-fm/traces/*/stream.ndjson`) as
// `antithesis-fm/tracekit/check/streamcheck.py` checks it with TLC: Check returns ACCEPTED n,
// REJECTED k, VIOLATED k (with the properties broken) or ERROR (where TLC would stop with an
// evaluation error).
//
// The binding is deterministic: from a state, at most one of GC and Step is enabled (B 623, 766),
// and Step has at most one successor. Its existentials over facts (`\E m \in Storing(..)`, B 179;
// `\E m \in Deleting(..)`, B 203) give the same successor for every witness (what StoreEntries and
// DeleteSuffix write depends only on the event and the node's term), the disjuncts of Boot (B
// 137-144, by `~Recovered`) and of LogDelete (B 194-205, by junk's sign, base and, for the last
// two, BaseWithinSnapshot) exclude each other, and its CHOOSEs pick a fixed element (FirstDiff, B
// 512: the least; the snapshot request of B 593: the least in TLC's order of values). So TLC's
// breadth-first search with one worker keeps one state per event, and so does Check: no search.
// Where the TLA+ has several witnesses the transcription evaluates them all, as TLC does (an
// evaluation error in any is an error), and panics with a NondetError if two successors differ.
//
// The transcription follows the TLA+ text definition by definition, with the same names; each
// function's comment names the definition and its lines (M = HashicorpRaft.tla, B =
// RaftBinding.tla). Conjunctions are evaluated in the TLA+ order, and a LET definition only where
// the TLA+ uses it, so that the evaluation errors TLC would raise are raised at the same points
// (as panics with an EvalError, which Check reports as ERROR). In an action, TLC explores every
// disjunct and every witness of an existential (its successor-generation semantics), so an error in
// a later disjunct is an error even when an earlier one holds; the transcription does the same
// where a later disjunct can raise one.
//
// TLA+ values become Go values:
//
//   - a server is its name, a string (Nil is Config.Nil, "" in every configuration);
//   - a set of servers is a Set, a sorted slice of names without duplicates;
//   - a sequence is a slice (TLA+'s s[k] is s[k-1]); a log is a []Entry;
//   - a record is a struct; a function on Server is a slice indexed like Config.Server;
//   - a function on terms (ledLog, termLen) is a slice of (term, value) pairs sorted by term, its
//     DOMAIN the terms present; done[n], a function on facts, is a slice of (fact, count) pairs;
//   - the facts of msgs are Facts, one struct with every field of the seven shapes (vote, prevote,
//     grant, pregrant, timeoutnow, append, ack), a field its shape lacks zero.
//
// Values are never written once built: an action builds its successor from copies (the set*
// helpers).
//
// The model's commits and applied are left out: the binding never changes them (it checks its
// safety properties on chain, termLen and srvLen instead, B 16-18) and nothing it evaluates reads
// them. Values is not used by the binding.
//
// Go subset (for Goose, as examples/raft/antithesis/check): slices, structs, strings compared
// whole, integer arithmetic, panics; no maps, closures, generics, fmt, sort or strings in the
// checking code (fmt only in the !goose files).
//
// Not reproduced: TLC's limit of 65,535 states per behaviour, TLC's integer-overflow errors (the
// reader truncates numbers to 32 bits as TraceKit.java's getAsInt does; no honest stream comes near
// 2^31), the exact error text, and an evaluation error TLC raises for a value of one kind compared
// with another inside a fact (the reader marks a field of the wrong kind, and reading it is the
// error).
package check

// EvalError is an evaluation error TLC would raise (a sequence applied outside its domain, a field
// a record lacks, a function applied outside its domain, a CASE with no arm true): the
// transcription panics with one, and Check reports it as ERROR.
type EvalError struct {
	What string
}

func (e EvalError) Error() string { return "TLC evaluation error: " + e.What }

func evalError(what string) {
	panic(EvalError{What: what})
}

// NondetError says the binding gave an event two different successors, where the package comment
// argues it gives one: TLC's frontier would hold two states. Check reports it as ERROR; the
// differential test would then disagree with TLC (whose distinct-state count it also compares).
type NondetError struct {
	What string
}

func (e NondetError) Error() string { return "two successors: " + e.What }

func nondet(what string) {
	panic(NondetError{What: what})
}

// ---------------------------------------------------------------------------------------------
// Sets of servers.

// Set is a finite set of server names: sorted, without duplicates. Never written.
type Set []string

func strLess(a, b string) bool { return a < b }

// SetAdd is `s \cup {x}`.
func SetAdd(s Set, x string) Set {
	k := 0
	for k < len(s) && strLess(s[k], x) {
		k++
	}
	if k < len(s) && s[k] == x {
		return s
	}
	out := make(Set, 0, len(s)+1)
	out = append(out, s[:k]...)
	out = append(out, x)
	out = append(out, s[k:]...)
	return out
}

// SetRemove is `s \ {x}`.
func SetRemove(s Set, x string) Set {
	if !s.Has(x) {
		return s
	}
	out := make(Set, 0, len(s))
	for _, y := range s {
		if y != x {
			out = append(out, y)
		}
	}
	return out
}

// SetOf is the set of the elements of a slice.
func SetOf(xs []string) Set {
	var s Set
	for _, x := range xs {
		s = SetAdd(s, x)
	}
	return s
}

// Has is `x \in s`.
func (s Set) Has(x string) bool {
	for _, y := range s {
		if y == x {
			return true
		}
	}
	return false
}

// Union is `s \cup t`.
func (s Set) Union(t Set) Set {
	out := s
	for _, x := range t {
		out = SetAdd(out, x)
	}
	return out
}

// Minus is `s \ t`.
func (s Set) Minus(t Set) Set {
	var out Set
	for _, x := range s {
		if !t.Has(x) {
			out = append(out, x)
		}
	}
	return out
}

// Equal is `s = t`.
func (s Set) Equal(t Set) bool {
	if len(s) != len(t) {
		return false
	}
	for k := range s {
		if s[k] != t[k] {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------------------------------
// Entries and logs.

// Entry is a log entry, `[term |-> t, type |-> ty, value |-> v]` (M 75 `Entry`): its value is a
// string (a command's payload, Nil for the others).
type Entry struct {
	Term  int
	Type  string
	Value string
}

// EntriesEqual is equality of two sequences of entries.
func EntriesEqual(a, b []Entry) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if a[k] != b[k] {
			return false
		}
	}
	return true
}

// At is `l[k]`: an EvalError outside 1..Len(l).
func At(l []Entry, k int) Entry {
	if k < 1 || k > len(l) {
		evalError("a sequence of entries applied outside its domain")
	}
	return l[k-1]
}

// SubSeq is Sequences' `SubSeq(s, m, n)`: <<>> when m > n, otherwise s[m..n], an EvalError if
// that is not within 1..Len(s) (as TLC's SubSeq).
func SubSeq(s []Entry, m, n int) []Entry {
	if m > n {
		return nil
	}
	if m < 1 || n > len(s) {
		evalError("SubSeq outside the sequence")
	}
	return s[m-1 : n]
}

// Concat is `a \o b`, a new slice.
func Concat(a, b []Entry) []Entry {
	out := make([]Entry, 0, len(a)+len(b))
	out = append(out, a...)
	out = append(out, b...)
	return out
}

// IsPrefix is M 72 `IsPrefix(a, b) == Len(a) <= Len(b) /\ a = SubSeq(b, 1, Len(a))`.
func IsPrefix(a, b []Entry) bool {
	return len(a) <= len(b) && EntriesEqual(a, SubSeq(b, 1, len(a)))
}

// TermAt is M 73 `TermAt(l, k) == IF k > 0 /\ k <= Len(l) THEN l[k].term ELSE 0`.
func TermAt(l []Entry, k int) int {
	if k > 0 && k <= len(l) {
		return l[k-1].Term
	}
	return 0
}

// Min is M 69.
func Min(a, b int) int {
	if a <= b {
		return a
	}
	return b
}

// Max is M 70.
func Max(a, b int) int {
	if a >= b {
		return a
	}
	return b
}

// compareEntries is TLC's order of two sequences of entries (Value.compareTo: a tuple by its
// length, then element by element; an entry record field by field in the order of their names,
// term, type, value; strings as Java's String.compareTo, the byte order for ASCII).
func compareEntries(a, b []Entry) int {
	if len(a) != len(b) {
		return cmpInt(len(a), len(b))
	}
	for k := range a {
		if c := cmpInt(a[k].Term, b[k].Term); c != 0 {
			return c
		}
		if c := cmpStr(a[k].Type, b[k].Type); c != 0 {
			return c
		}
		if c := cmpStr(a[k].Value, b[k].Value); c != 0 {
			return c
		}
	}
	return 0
}

func cmpInt(a, b int) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

func cmpStr(a, b string) int {
	if a < b {
		return -1
	}
	if a > b {
		return 1
	}
	return 0
}

// ---------------------------------------------------------------------------------------------
// Facts and records of the model.

// Fact is a fact of msgs, one of seven shapes (the fields each has):
//
//   - "vote", "prevote" (M 166-168, M 118-120): src, term, lastLogIndex, lastLogTerm;
//   - "grant", "pregrant" (M 217, M 136): src, dst, term;
//   - "timeoutnow" (M 149): src, dst;
//   - "append" (M 270-272): src, dst, term, prevLogIndex, prevLogTerm, entries, commit;
//   - "ack" (M 349-350): src, dst, term, index.
//
// The fields a shape lacks are zero, and a type has one shape, so Equal is TLA+'s equality of the
// records.
type Fact struct {
	Type         string
	Src          string
	Dst          string
	Term         int
	LastLogIndex int
	LastLogTerm  int
	PrevLogIndex int
	PrevLogTerm  int
	Entries      []Entry
	Commit       int
	Index        int
}

// Equal is `f = g`.
func (f Fact) Equal(g Fact) bool {
	return f.Type == g.Type && f.Src == g.Src && f.Dst == g.Dst && f.Term == g.Term &&
		f.LastLogIndex == g.LastLogIndex && f.LastLogTerm == g.LastLogTerm && f.PrevLogIndex == g.PrevLogIndex &&
		f.PrevLogTerm == g.PrevLogTerm && f.Commit == g.Commit && f.Index == g.Index &&
		EntriesEqual(f.Entries, g.Entries)
}

// compareAppend is TLC's order of two append requests (records compared field by field in the
// order of their names: commit, dst, entries, prevLogIndex, prevLogTerm, src, term, type).
func compareAppend(a, b Fact) int {
	if c := cmpInt(a.Commit, b.Commit); c != 0 {
		return c
	}
	if c := cmpStr(a.Dst, b.Dst); c != 0 {
		return c
	}
	if c := compareEntries(a.Entries, b.Entries); c != 0 {
		return c
	}
	if c := cmpInt(a.PrevLogIndex, b.PrevLogIndex); c != 0 {
		return c
	}
	if c := cmpInt(a.PrevLogTerm, b.PrevLogTerm); c != 0 {
		return c
	}
	if c := cmpStr(a.Src, b.Src); c != 0 {
		return c
	}
	if c := cmpInt(a.Term, b.Term); c != 0 {
		return c
	}
	return cmpStr(a.Type, b.Type)
}

func factsHas(s []Fact, f Fact) bool {
	for _, g := range s {
		if g.Equal(f) {
			return true
		}
	}
	return false
}

// factsAdd is `s \cup {f}`.
func factsAdd(s []Fact, f Fact) []Fact {
	if factsHas(s, f) {
		return s
	}
	out := make([]Fact, 0, len(s)+1)
	out = append(out, s...)
	return append(out, f)
}

// factsMinus is `s \ t`.
func factsMinus(s, t []Fact) []Fact {
	var out []Fact
	for _, f := range s {
		if !factsHas(t, f) {
			out = append(out, f)
		}
	}
	return out
}

// VoteRec is `[voter |-> i, term |-> t, cand |-> c]` (M 210).
type VoteRec struct {
	Voter string
	Term  int
	Cand  string
}

func votesHas(s []VoteRec, v VoteRec) bool {
	for _, w := range s {
		if w == v {
			return true
		}
	}
	return false
}

func votesAdd(s []VoteRec, v VoteRec) []VoteRec {
	if votesHas(s, v) {
		return s
	}
	out := make([]VoteRec, 0, len(s)+1)
	out = append(out, s...)
	return append(out, v)
}

func votesMinus(s, t []VoteRec) []VoteRec {
	var out []VoteRec
	for _, v := range s {
		if !votesHas(t, v) {
			out = append(out, v)
		}
	}
	return out
}

// LeaderRec is `[server |-> i, term |-> t]` (M 231).
type LeaderRec struct {
	Server string
	Term   int
}

func leadersHas(s []LeaderRec, l LeaderRec) bool {
	for _, m := range s {
		if m == l {
			return true
		}
	}
	return false
}

func leadersAdd(s []LeaderRec, l LeaderRec) []LeaderRec {
	if leadersHas(s, l) {
		return s
	}
	out := make([]LeaderRec, 0, len(s)+1)
	out = append(out, s...)
	return append(out, l)
}

// Confirmed is `[term |-> t, index |-> k]` (M 50-52).
type Confirmed struct {
	Term  int
	Index int
}

// ---------------------------------------------------------------------------------------------
// Functions on terms.

// TermLog is one point of a function from terms to logs.
type TermLog struct {
	T int
	L []Entry
}

// TermLogs is a function from terms to logs (ledLog), sorted by term.
type TermLogs []TermLog

// Has is `t \in DOMAIN f`.
func (f TermLogs) Has(t int) bool {
	for _, p := range f {
		if p.T == t {
			return true
		}
	}
	return false
}

// Get is `f[t]`: an EvalError outside the domain.
func (f TermLogs) Get(t int) []Entry {
	for _, p := range f {
		if p.T == t {
			return p.L
		}
	}
	evalError("ledLog applied outside its domain")
	return nil
}

// With is M 221 `WithLed(t, l) == [u \in DOMAIN ledLog \cup {t} |-> IF u = t THEN l ELSE
// ledLog[u]]`.
func (f TermLogs) With(t int, l []Entry) TermLogs {
	out := make(TermLogs, 0, len(f)+1)
	done := false
	for _, p := range f {
		if !done && t <= p.T {
			out = append(out, TermLog{T: t, L: l})
			done = true
			if p.T == t {
				continue
			}
		}
		out = append(out, p)
	}
	if !done {
		out = append(out, TermLog{T: t, L: l})
	}
	return out
}

// TermInt is one point of a function from terms to integers.
type TermInt struct {
	T int
	V int
}

// TermInts is a function from terms to integers (termLen), sorted by term.
type TermInts []TermInt

// Has is `t \in DOMAIN f`.
func (f TermInts) Has(t int) bool {
	for _, p := range f {
		if p.T == t {
			return true
		}
	}
	return false
}

// Get is `f[t]`: an EvalError outside the domain.
func (f TermInts) Get(t int) int {
	for _, p := range f {
		if p.T == t {
			return p.V
		}
	}
	evalError("termLen applied outside its domain")
	return 0
}

// With is `[x \in DOMAIN f \cup {t} |-> IF x = t THEN v ELSE f[x]]`.
func (f TermInts) With(t int, v int) TermInts {
	out := make(TermInts, 0, len(f)+1)
	done := false
	for _, p := range f {
		if !done && t <= p.T {
			out = append(out, TermInt{T: t, V: v})
			done = true
			if p.T == t {
				continue
			}
		}
		out = append(out, p)
	}
	if !done {
		out = append(out, TermInt{T: t, V: v})
	}
	return out
}

// DoneItem is one point of done[n] (B 14, 573-578): copies of an append request sent to n and not
// replied to.
type DoneItem struct {
	M Fact
	C int
}

// Count is B 577 `Count(f, m) == IF m \in DOMAIN f THEN f[m] ELSE 0`.
func Count(f []DoneItem, m Fact) int {
	for _, p := range f {
		if p.M.Equal(m) {
			return p.C
		}
	}
	return 0
}

// Bump is B 578 `Bump(f, m, d) == [x \in DOMAIN f \cup {m} |-> IF x = m THEN Count(f, m) + d ELSE
// f[x]]`.
func Bump(f []DoneItem, m Fact, d int) []DoneItem {
	out := make([]DoneItem, 0, len(f)+1)
	found := false
	for _, p := range f {
		if !found && p.M.Equal(m) {
			out = append(out, DoneItem{M: p.M, C: p.C + d})
			found = true
		} else {
			out = append(out, p)
		}
	}
	if !found {
		out = append(out, DoneItem{M: m, C: d})
	}
	return out
}
