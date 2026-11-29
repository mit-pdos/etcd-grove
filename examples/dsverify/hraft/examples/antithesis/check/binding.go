package check

// The operators and actions of RaftBinding.tla (B). An action returns its successor and true, or
// (nil, false) where the TLA+ action is false. A node is a name n (the report's `node`) and, once
// the TLA+ applies a function to it, its position k (State.idx).

// ---------------------------------------------------------------------------------------------
// Facts as the model writes them, from reported fields (B 30-66).

// VoteFact is B 32-34.
func VoteFact(src string, r *Req) Fact {
	return Fact{Type: "vote", Src: src, Term: r.term(), LastLogIndex: r.lastLogIndex(), LastLogTerm: r.lastLogTerm()}
}

// AppendFact is B 36-39. r is a reported request or a SnapReq.
func AppendFact(src, dst string, r *Req) Fact {
	return Fact{Type: "append", Src: src, Dst: dst, Term: r.term(), PrevLogIndex: r.prevLogIndex(),
		PrevLogTerm: r.prevLogTerm(), Entries: r.entries(), Commit: r.commit()}
}

// PreVoteFact is B 41-43.
func PreVoteFact(src string, r *Req) Fact {
	return Fact{Type: "prevote", Src: src, Term: r.term(), LastLogIndex: r.lastLogIndex(), LastLogTerm: r.lastLogTerm()}
}

// PreGrantFact is B 45.
func PreGrantFact(src, dst string, r *Req) Fact {
	return Fact{Type: "pregrant", Src: src, Dst: dst, Term: r.term()}
}

// TimeoutNowFact is B 47.
func TimeoutNowFact(src, dst string) Fact {
	return Fact{Type: "timeoutnow", Src: src, Dst: dst}
}

// SnapReq is B 50-54: the InstallSnapshot request q (index, lastTerm) as the Installable append
// request, a record with the fields of a reported append request.
func (s *State) SnapReq(q *Req) *Req {
	t := q.term()
	var es []Entry
	if s.LedLog.Has(q.term()) && q.index() <= len(s.LedLog.Get(q.term())) {
		es = SubSeq(s.LedLog.Get(q.term()), 1, q.index())
	}
	return &Req{Has: QTerm | QPrevLogIndex | QPrevLogTerm | QEntries | QCommit, Term: t, PrevLogIndex: 0,
		PrevLogTerm: 0, Entries: es, Commit: q.index()}
}

// SnapFacts is B 60-62: the requests to install the snapshot q that src has sent to n.
func (s *State) SnapFacts(n, src string, q *Req) []Fact {
	var out []Fact
	for _, m := range s.Msgs {
		if Installable(m) && m.Src == src && m.Dst == n && m.Term == q.term() && len(m.Entries) == q.index() &&
			m.Commit == q.index() {
			out = append(out, m)
		}
	}
	return out
}

// AckFact is B 64-66.
func AckFact(src, dst string, r *Req) Fact {
	return Fact{Type: "ack", Src: src, Dst: dst, Term: r.term(), Index: r.prevLogIndex() + len(r.entries())}
}

// ---------------------------------------------------------------------------------------------
// Announced writes (B 68-144).

// Pre is B 72-75, the pre-image of node k's next write, with the facts it adds (B 77-79
// `Remember`'s `msgs' \ msgs`, `votes' \ votes`) left empty.
func (s *State) Pre(k int) *Undo {
	return &Undo{Term: s.CurrentTerm[k], VoteTerm: s.VoteTerm[k], VoteFor: s.VoteFor[k], Keep: len(s.Log[k]),
		Suffix: nil, Confirmed: s.Confirmed[k], Snap: s.Snap[k], Base: s.Base[k]}
}

// Remember is B 77-79: ns (the successor) with undo[k] = pre and the facts the step added.
func (s *State) Remember(ns *State, k int, pre *Undo) *State {
	u := *pre
	u.Msgs = factsMinus(ns.Msgs, s.Msgs)
	u.Votes = votesMinus(ns.Votes, s.Votes)
	out := ns.clone()
	out.Undo = setUndo(s.Undo, k, &u)
	return out
}

// BootSnapIndex is B 84.
func BootSnapIndex(ev *Event) int {
	if ev.has(FSnapIndex) {
		return ev.snapIndex()
	}
	return 0
}

// BootSnapTerm is B 85.
func BootSnapTerm(ev *Event) int {
	if ev.has(FSnapTerm) {
		return ev.snapTerm()
	}
	return 0
}

// BootFirst is B 86.
func BootFirst(ev *Event) int {
	if ev.has(FFirstIndex) {
		return ev.firstIndex()
	}
	return 1
}

// EffLog is B 90.
func EffLog(l, sn []Entry, b int) []Entry {
	if b >= len(l) && len(sn) >= len(l) {
		return sn
	}
	return l
}

// JunkAt is B 92.
func (s *State) JunkAt(k int) int {
	if s.Junk[k] > 0 {
		return s.Junk[k]
	}
	return 0 - s.Junk[k]
}

// recoveredHead is B 98-100, the conjuncts of Recovered before its LET (they read neither l nor
// b, which are evaluated only after them).
func recoveredHead(ev *Event, t, vt int, vf string, sn []Entry) bool {
	if ev.term() != t {
		return false
	}
	if ev.voteTerm() != vt {
		return false
	}
	if ev.voteFor() != vf {
		return false
	}
	if BootSnapIndex(ev) != len(sn) {
		return false
	}
	if len(sn) > 0 && BootSnapTerm(ev) != At(sn, len(sn)).Term {
		return false
	}
	return true
}

// recoveredTail is B 101-107, Recovered's LET.
func (s *State) recoveredTail(k int, ev *Event, l, sn []Entry, b int) bool {
	var last0, last1 int
	if ev.lastIndex() >= BootSnapIndex(ev) {
		last0 = ev.lastIndex()
		last1 = ev.lastTerm()
	} else {
		last0 = BootSnapIndex(ev)
		last1 = BootSnapTerm(ev)
	}
	le := EffLog(l, sn, b)
	first := last0 == len(le) && last1 == TermAt(le, len(le)) &&
		(ev.lastIndex() <= BootSnapIndex(ev) || BootFirst(ev) == b+1 || s.Junk[k] != 0)
	// TLC explores the second disjunct too (an action); it reads nothing the first has not.
	second := s.Junk[k] != 0 && ev.lastIndex() == s.JunkAt(k)
	return first || second
}

// Recovered is B 97-107: the boot report matches durable state (t, vt, vf, l, sn, b).
func (s *State) Recovered(k int, ev *Event, t, vt int, vf string, l, sn []Entry, b int) bool {
	return recoveredHead(ev, t, vt, vf, sn) && s.recoveredTail(k, ev, l, sn, b)
}

// RestartAs is B 110-127.
func (s *State) RestartAs(k int, u *Undo, l []Entry) *State {
	ns := s.clone()
	ns.CurrentTerm = setInt(s.CurrentTerm, k, u.Term)
	ns.VoteTerm = setInt(s.VoteTerm, k, u.VoteTerm)
	ns.VoteFor = setStr(s.VoteFor, k, u.VoteFor)
	ns.Log = setLog(s.Log, k, EffLog(l, u.Snap, u.Base))
	ns.Snap = setLog(s.Snap, k, u.Snap)
	ns.Base = setInt(s.Base, k, u.Base)
	ns.Confirmed = setConfirmed(s.Confirmed, k, u.Confirmed)
	ns.Role = setStr(s.Role, k, Follower)
	ns.CommitIndex = setInt(s.CommitIndex, k, 0)
	ns.LastApplied = setInt(s.LastApplied, k, len(u.Snap))
	ns.Transfer = setBool(s.Transfer, k, false)
	ns.Msgs = factsMinus(s.Msgs, u.Msgs)
	ns.Votes = votesMinus(s.Votes, u.Votes)
	// An undone leader append was never sent.
	if s.Role[k] == Leader && s.LedLog.Has(s.CurrentTerm[k]) {
		ns.LedLog = s.LedLog.With(s.CurrentTerm[k], l)
	}
	return ns
}

// Boot is B 129-144.
func (s *State) Boot(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		// Not bootstrapped yet, or killed during bootstrap.
		ready := s.Ready
		if ev.lastIndex() >= 1 {
			ready = SetAdd(s.Ready, n)
		}
		if ev.lastIndex() >= 1 {
			k := s.idx(n)
			if !s.Recovered(k, ev, s.CurrentTerm[k], s.VoteTerm[k], s.VoteFor[k], s.Log[k], s.Snap[k], s.Base[k]) {
				return nil, false
			}
		}
		ns := s.clone()
		ns.Ready = ready
		return ns, true
	}
	k := s.idx(n)
	undo := setUndo(s.Undo, k, nil) // Forget(n)
	var out *State
	cur := s.Recovered(k, ev, s.CurrentTerm[k], s.VoteTerm[k], s.VoteFor[k], s.Log[k], s.Snap[k], s.Base[k])
	if cur {
		out = s.Restart(k)
		out.Undo = undo
	}
	// The second disjunct, explored by TLC as well; ~Recovered(current) is cur, already evaluated.
	if s.Undo[k] != nil && !cur {
		u := s.Undo[k]
		if recoveredHead(ev, u.Term, u.VoteTerm, u.VoteFor, u.Snap) {
			l := Concat(SubSeq(s.Log[k], 1, u.Keep), u.Suffix)
			if s.recoveredTail(k, ev, l, u.Snap, u.Base) {
				out = s.RestartAs(k, u, l)
				out.Undo = undo
			}
		}
	}
	return out, out != nil
}

// ---------------------------------------------------------------------------------------------
// Writes (B 147-205).

// StableSet is B 149-161.
func (s *State) StableSet(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return s.clone(), true
	}
	k := s.idx(n)
	var ns *State
	ok := false
	key := ev.key()
	if key == "CurrentTerm" {
		if ev.value().int() == s.CurrentTerm[k] {
			ns, ok = s.clone(), true
		} else if s.Role[k] == Candidate && ev.value().int() == s.CurrentTerm[k]+1 {
			ns, ok = s.StartElection(k)
		} else {
			ns, ok = s.AdoptTerm(k, ev.value().int())
		}
	} else if key == "LastVoteTerm" {
		if ev.value().int() == s.CurrentTerm[k] {
			ns, ok = s.SetVoteTerm(k)
		}
	} else if key == "LastVoteCand" {
		ns, ok = s.setVoteForValue(k, ev.value())
	}
	if !ok {
		return nil, false
	}
	return s.Remember(ns, k, s.Pre(k)), true
}

// setVoteForValue is M 197-201 `SetVoteFor(i, c)` for c the reported value, read lazily: compared
// with the vote facts' sources in MayVote (an EvalError for a number if there is one to compare).
func (s *State) setVoteForValue(k int, v Scalar) (*State, bool) {
	if !v.IsStr {
		if s.VoteTerm[k] == s.CurrentTerm[k] {
			return nil, false
		}
		for _, m := range s.Msgs {
			if m.Type == "vote" {
				evalError("a number compared with a server (LastVoteCand's value)")
			}
		}
		return nil, false
	}
	return s.SetVoteFor(k, v.Str)
}

// LogStore is B 170-181, with Storing (B 164-168) evaluated as TLC enumerates it: every witness's
// successor is computed (an error in any is an error) and they must agree.
func (s *State) LogStore(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		// Bootstrap stores the configuration entry the model starts with.
		if ev.first() != 1 {
			return nil, false
		}
		es := ev.entries()
		if !EntriesEqual(es, s.Log[s.idx(n)]) {
			return nil, false
		}
		ns := s.clone()
		ns.Ready = SetAdd(s.Ready, n)
		return ns, true
	}
	k := s.idx(n)
	if ev.first() != len(s.Log[k])+1 {
		return nil, false
	}
	var ns *State
	if s.Role[k] == Leader {
		var ok bool
		ns, ok = s.LeaderAppend(k, ev.entries())
		if !ok {
			return nil, false
		}
	} else {
		first := ev.first()
		for _, m := range s.Msgs {
			// Storing(n, first, es)'s predicate, then StoreEntries for a witness.
			if !(m.Type == "append" && m.Dst == n && m.Term == s.CurrentTerm[k] && first > m.PrevLogIndex &&
				first-m.PrevLogIndex <= len(m.Entries)) {
				continue
			}
			if !EntriesEqual(SubSeq(m.Entries, first-m.PrevLogIndex, len(m.Entries)), ev.entries()) {
				continue
			}
			w, ok := s.StoreEntries(k, m, first-m.PrevLogIndex)
			if !ok {
				continue
			}
			if ns != nil && !(EntriesEqual(ns.Log[k], w.Log[k]) && ns.Confirmed[k] == w.Confirmed[k]) {
				nondet("log.store: two requests store different logs")
			}
			if ns == nil {
				ns = w
			}
		}
		if ns == nil {
			return nil, false
		}
	}
	return s.Remember(ns, k, s.Pre(k)), true
}

// LogDelete is B 191-205, its four disjuncts all explored (they exclude each other: an event with
// two successors is a NondetError), Deleting (B 183-186) as Storing in LogStore.
func (s *State) LogDelete(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return nil, false
	}
	k := s.idx(n)
	var out *State
	count := 0
	// The old log a snapshot replaced (R4): no step.
	if s.Junk[k] > 0 && ev.to() == s.Junk[k] {
		out = s.clone()
		count++
	}
	// A range already compacted: no step.
	if s.Junk[k] <= 0 && ev.to() <= s.Base[k] {
		out = s.clone()
		count++
	}
	// CompactLog.
	if s.Junk[k] <= 0 && ev.from() <= s.Base[k]+1 {
		if w, ok := s.CompactLog(k, ev.to()); ok {
			out = s.Remember(w, k, s.Pre(k))
			count++
		}
	}
	// DeleteSuffix from the first conflict.
	if s.Junk[k] <= 0 && ev.from() > s.Base[k] && ev.to() == len(s.Log[k]) {
		from := ev.from()
		var ds *State
		for _, m := range s.Msgs {
			if !(m.Type == "append" && m.Dst == n && m.Term == s.CurrentTerm[k] && from > m.PrevLogIndex &&
				from-m.PrevLogIndex <= len(m.Entries)) {
				continue
			}
			w, ok := s.DeleteSuffix(k, m, from-m.PrevLogIndex)
			if !ok {
				continue
			}
			if ds != nil && !(EntriesEqual(ds.Log[k], w.Log[k]) && ds.Confirmed[k] == w.Confirmed[k]) {
				nondet("log.delete: two requests delete differently")
			}
			if ds == nil {
				ds = w
			}
		}
		if ds != nil {
			pre := s.Pre(k)
			pre.Keep = from - 1
			pre.Suffix = SubSeq(s.Log[k], from, len(s.Log[k]))
			out = s.Remember(ds, k, pre)
			count++
		}
	}
	if count > 1 {
		nondet("log.delete: two of its disjuncts hold")
	}
	return out, out != nil
}

// ---------------------------------------------------------------------------------------------
// Roles (B 208-217).

// Role is B 211-217.
func (s *State) Role_(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return s.clone(), true
	}
	k := s.idx(n)
	r := ev.role()
	if r == "follower" {
		return s.BecomeFollower(k), true
	}
	if r == "candidate" {
		if s.Tn.Has(n) {
			return s.TimeoutNow(k)
		}
		return s.BecomeCandidate(k), true
	}
	if r == "leader" {
		return s.BecomeLeader(k)
	}
	return s.clone(), true
}

// ---------------------------------------------------------------------------------------------
// Requests sent (B 220-334).

// LedCommit is B 225-228.
func (s *State) LedCommit(k int, c int) bool {
	if !(c <= len(s.Log[k])) {
		return false
	}
	t := At(s.Log[k], c).Term
	if !leadersHas(s.Leaders, LeaderRec{Server: s.name(k), Term: t}) {
		return false
	}
	return s.IsQuorum(s.Acked(k, At(s.Log[k], c).Term, c))
}

// RecordedIn is B 232-235.
func (s *State) RecordedIn(l []Entry, c int, t int) bool {
	if !(c <= len(l) && c <= len(s.Chain)) {
		return false
	}
	found := false
	for _, p := range s.TermLen {
		if p.T <= t && p.V >= c {
			found = true
			break
		}
	}
	if !found {
		return false
	}
	return EntriesEqual(SubSeq(s.Chain, 1, c), SubSeq(l, 1, c))
}

// SendCommits is B 238.
func (s *State) SendCommits(l []Entry, c int, t int) bool {
	return c > 0 && !s.RecordedIn(l, c, t)
}

// FromLed is B 265-280, also the guards of SendAppendWithCommit (B 243-254) on the current state:
// n the sender, j = ev.peer the receiver (read where the TLA+ reads it), r the request.
func (s *State) FromLed(n string, ev *Event, r *Req) bool {
	t := r.term()
	if !leadersHas(s.Leaders, LeaderRec{Server: n, Term: t}) {
		return false
	}
	if !s.LedLog.Has(t) {
		return false
	}
	if ev.peer() == n {
		return false
	}
	l := s.LedLog.Get(t)
	p := r.prevLogIndex()
	if !(p+len(r.entries()) <= len(l)) {
		return false
	}
	if r.prevLogTerm() != TermAt(l, p) {
		return false
	}
	if !EntriesEqual(r.entries(), SubSeq(l, p+1, p+len(r.entries()))) {
		return false
	}
	c := r.commit()
	if s.SendCommits(l, c, t) {
		k := s.idx(n)
		if !s.LedCommit(k, c) {
			return false
		}
		if !(At(s.Log[k], c).Term <= t) {
			return false
		}
		if !(c <= len(l) && EntriesEqual(SubSeq(s.Log[k], 1, c), SubSeq(l, 1, c))) {
			return false
		}
	}
	return true
}

// SendAppendWithCommit is B 243-262: SendAppend, preceded by an unseen LeaderCommit if c is not yet
// covered. Its guards are FromLed's, already evaluated (Send).
func (s *State) SendAppendWithCommit(n string, j string, r *Req) *State {
	// (Its guards repeat FromLed's: evaluated again they raise no error FromLed did not.)
	t := r.term()
	c := r.commit()
	l := s.LedLog.Get(t)
	ns := s.clone()
	if s.SendCommits(l, c, t) {
		k := s.idx(n)
		ns.CommitIndex = setInt(s.CommitIndex, k, Max(s.CommitIndex[k], c))
	}
	ns.Msgs = factsAdd(s.Msgs, AppendFact(n, j, r))
	return ns
}

// Over is B 304.
func (s *State) Over(t int) bool {
	for _, ct := range s.CurrentTerm {
		if !(ct > t) {
			return false
		}
	}
	return true
}

// Send is B 306-334.
func (s *State) Send(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return nil, false
	}
	k := s.idx(n)
	kind := ev.kind()
	if kind == "vote" {
		// Fact since StartElection; may be sent after it was forgotten. (Both disjuncts explored.)
		a := factsHas(s.Msgs, VoteFact(n, ev.req()))
		b := s.Over(ev.req().term())
		if !(a || b) {
			return nil, false
		}
		return s.clone(), true
	}
	if kind == "prevote" {
		if !s.Cfg.PreVote {
			return nil, false
		}
		m := PreVoteFact(n, ev.req())
		if !factsHas(s.Msgs, m) && s.Role[k] == Candidate && m.Equal(s.PreVoteRequest(k, s.CurrentTerm[k]+1)) {
			return s.SendPreVote(k)
		}
		return s.clone(), true
	}
	if kind == "timeoutnow" {
		if factsHas(s.Msgs, TimeoutNowFact(n, ev.peer())) {
			return s.clone(), true
		}
		return s.SendTimeoutNow(k, ev.peer())
	}
	if kind == "heartbeat" || kind == "append" {
		if s.Over(ev.req().term()) {
			return s.clone(), true
		}
		if !s.FromLed(n, ev, ev.req()) {
			return nil, false
		}
		return s.SendAppendWithCommit(n, ev.peer(), ev.req()), true
	}
	if kind == "snapshot" {
		if s.Over(ev.req().term()) {
			return s.clone(), true
		}
		r := s.SnapReq(ev.req())
		if len(r.Entries) != ev.req().index() {
			return nil, false
		}
		if !(ev.req().index() >= 1) {
			return nil, false
		}
		if At(r.Entries, ev.req().index()).Term != ev.req().lastTerm() {
			return nil, false
		}
		if !s.FromLed(n, ev, r) {
			return nil, false
		}
		return s.SendAppendWithCommit(n, ev.peer(), r), true
	}
	return nil, false
}

// ---------------------------------------------------------------------------------------------
// rpc.reply (B 337-413).

// LateCommit is B 340-342.
func (s *State) LateCommit(ns *State, k int, c int) (*State, bool) {
	if !s.LedCommit(k, c) {
		return nil, false
	}
	out := ns.clone()
	out.CommitIndex = setInt(s.CommitIndex, k, c)
	return out, true
}

// moved is B 347's `moved == ev.commit > commitIndex[n]`, evaluated where used.
func (s *State) moved(k int, ev *Event) bool { return ev.commit() > s.CommitIndex[k] }

// commitMove is B 353 `IF moved THEN LateCommit(n, ev.commit) ELSE UNCHANGED commitIndex`.
func (s *State) commitMove(ns *State, k int, ev *Event) (*State, bool) {
	if s.moved(k, ev) {
		return s.LateCommit(ns, k, ev.commit())
	}
	return ns, true
}

// Confirm is M 310 for node k, as B uses it: confirmed' with confirmed[k] = [term |-> t, index
// |-> IF confirmed[k].term = t THEN Max(confirmed[k].index, last) ELSE last].
func (s *State) confirmAck(k int, t int, last int) []Confirmed {
	idx := last
	if s.Confirmed[k].Term == t {
		idx = Max(s.Confirmed[k].Index, last)
	}
	return setConfirmed(s.Confirmed, k, Confirmed{Term: t, Index: idx})
}

// Reply is B 344-413.
func (s *State) Reply(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return s.clone(), true
	}
	k := s.idx(n)
	kind := ev.kind()
	if kind == "vote" {
		if ev.resp().granted() {
			if !votesHas(s.Votes, VoteRec{Voter: n, Term: ev.req().term(), Cand: ev.src()}) {
				return nil, false
			}
			ns := s.clone()
			ns.Msgs = factsAdd(s.Msgs, Fact{Type: "grant", Src: n, Dst: ev.src(), Term: ev.req().term()})
			return s.commitMove(ns, k, ev)
		}
		if !(ev.resp().term() <= s.CurrentTerm[k]) {
			return nil, false
		}
		return s.commitMove(s.clone(), k, ev)
	}
	if kind == "prevote" {
		// GrantPreVote, checked against the reported request; a fact only if the request is one.
		ns := s.clone()
		if ev.resp().granted() {
			if !(ev.src() != n) {
				return nil, false
			}
			m := PreVoteFact(ev.src(), ev.req())
			if !(m.Term >= s.CurrentTerm[k]) {
				return nil, false
			}
			if !s.UpToDate(m, k) {
				return nil, false
			}
			if factsHas(s.Msgs, m) {
				ns.Msgs = factsAdd(s.Msgs, PreGrantFact(n, ev.src(), ev.req()))
			}
		}
		return s.commitMove(ns, k, ev)
	}
	if kind == "timeoutnow" {
		// Already a candidate, so no role event was reported.
		if s.Tn.Has(n) {
			return s.TimeoutNow(k)
		}
		return s.clone(), true
	}
	if kind == "append" {
		if ev.resp().success() {
			// Ack, then FollowerCommit or LateCommit.
			m := AppendFact(ev.src(), n, ev.req())
			last := m.PrevLogIndex + len(m.Entries)
			if !factsHas(s.Msgs, m) {
				return nil, false
			}
			if s.CurrentTerm[k] != m.Term {
				return nil, false
			}
			if !s.PrevOk(k, m) {
				return nil, false
			}
			if !s.HasFirst(k, m, len(m.Entries)) {
				return nil, false
			}
			ns := s.clone()
			ns.Msgs = factsAdd(s.Msgs, AckFact(n, ev.src(), ev.req()))
			ns.Confirmed = s.confirmAck(k, m.Term, last)
			if !s.moved(k, ev) {
				return ns, true
			}
			if ev.commit() <= m.Commit {
				ns.CommitIndex = setInt(s.CommitIndex, k, ev.commit())
				return ns, true
			}
			return s.LateCommit(ns, k, ev.commit())
		}
		if !(ev.resp().term() <= s.CurrentTerm[k]) {
			return nil, false
		}
		return s.commitMove(s.clone(), k, ev)
	}
	if kind == "snapshot" {
		if ev.resp().success() {
			// Ack: the node holds the snapshot's entries (R4).
			if s.Pending[k] == nil {
				return nil, false
			}
			m := *s.Pending[k]
			last := len(m.Entries)
			if !Installable(m) {
				return nil, false
			}
			if last != ev.req().index() {
				return nil, false
			}
			if !factsHas(s.Msgs, m) {
				return nil, false
			}
			if s.CurrentTerm[k] != m.Term {
				return nil, false
			}
			if !s.HasFirst(k, m, last) {
				return nil, false
			}
			ns := s.clone()
			ns.Msgs = factsAdd(s.Msgs, Fact{Type: "ack", Src: n, Dst: m.Src, Term: m.Term, Index: last})
			ns.Confirmed = s.confirmAck(k, m.Term, last)
			if !s.moved(k, ev) {
				return ns, true
			}
			if ev.commit() <= m.Commit {
				ns.CommitIndex = setInt(s.CommitIndex, k, ev.commit())
				return ns, true
			}
			return s.LateCommit(ns, k, ev.commit())
		}
		if !(ev.resp().term() <= s.CurrentTerm[k]) {
			return nil, false
		}
		return s.commitMove(s.clone(), k, ev)
	}
	return nil, false
}

// Return is B 416-437: a successful reply must be one the model saw sent. Both disjuncts of each
// arm are explored (an action), so the second's fields are read even when the first holds.
func (s *State) Return(ev *Event) (*State, bool) {
	kind := ev.kind()
	if kind == "vote" {
		if ev.resp().granted() {
			a := factsHas(s.Msgs, Fact{Type: "grant", Src: ev.peer(), Dst: ev.node(), Term: ev.req().term()})
			// forgotten: n has left that term
			b := s.CurrentTerm[s.idx(ev.node())] > ev.req().term()
			if !(a || b) {
				return nil, false
			}
		}
		return s.clone(), true
	}
	if kind == "append" || kind == "heartbeat" {
		if ev.resp().success() {
			n := ev.node()
			a := false
			for _, m := range s.Msgs {
				if m.Type == "ack" && m.Src == ev.peer() && m.Dst == n && m.Term == ev.req().term() &&
					m.Index >= ev.req().prevLogIndex()+len(ev.req().entries()) {
					a = true
				}
			}
			// forgotten: n has left that term and its commit covers it
			k := s.idx(n)
			b := s.CurrentTerm[k] > ev.req().term() &&
				s.CommitIndex[k] >= ev.req().prevLogIndex()+len(ev.req().entries())
			if !(a || b) {
				return nil, false
			}
		}
		return s.clone(), true
	}
	if kind == "snapshot" {
		if ev.resp().success() {
			n := ev.node()
			a := false
			for _, m := range s.Msgs {
				if m.Type == "ack" && m.Src == ev.peer() && m.Dst == n && m.Term == ev.req().term() &&
					m.Index >= ev.req().index() {
					a = true
				}
			}
			b := s.CurrentTerm[s.idx(n)] > ev.req().term()
			if !(a || b) {
				return nil, false
			}
		}
		return s.clone(), true
	}
	// A pre-grant may answer a request that was never a fact.
	if kind == "prevote" || kind == "timeoutnow" {
		return s.clone(), true
	}
	return nil, false
}

// ---------------------------------------------------------------------------------------------
// fsm.apply (B 440-491).

// ApplyFollows is B 444.
func (s *State) ApplyFollows(k int, c int) bool { return c > s.CommitIndex[k] && !s.LedCommit(k, c) }

// Skipped is B 448.
func (s *State) Skipped(k int, n int) bool {
	for q := s.LastApplied[k] + 1; q <= n-1; q++ {
		if At(s.Log[k], q).Type == "command" {
			return true
		}
	}
	return false
}

// SeeCommit is B 452-468: ns with commitIndex, confirmed and msgs as the step sets them, or false.
func (s *State) SeeCommit(ns *State, k int, c int) (*State, bool) {
	if c <= s.CommitIndex[k] {
		return ns, true
	}
	if s.LedCommit(k, c) {
		out := ns.clone()
		out.CommitIndex = setInt(s.CommitIndex, k, c)
		return out, true
	}
	if s.Pending[k] == nil {
		return nil, false
	}
	m := *s.Pending[k]
	last := m.PrevLogIndex + len(m.Entries)
	if !factsHas(s.Msgs, m) {
		return nil, false
	}
	if s.CurrentTerm[k] != m.Term {
		return nil, false
	}
	if !s.PrevOk(k, m) {
		return nil, false
	}
	if !s.HasFirst(k, m, len(m.Entries)) {
		return nil, false
	}
	out := ns.clone()
	out.Msgs = factsAdd(s.Msgs, Fact{Type: "ack", Src: s.name(k), Dst: m.Src, Term: m.Term, Index: last})
	out.Confirmed = s.confirmAck(k, m.Term, last)
	if !(c <= m.Commit) {
		return nil, false
	}
	out.CommitIndex = setInt(s.CommitIndex, k, c)
	return out, true
}

// LateApply is B 472-476 (n at position k, known a server).
func (s *State) LateApply(k int, ev *Event) bool {
	if s.Pending[k] == nil || !Installable(*s.Pending[k]) {
		return false
	}
	if !(ev.index() <= len(s.Snap[k])) {
		return false
	}
	if !(ev.index() <= s.LastApplied[k]) {
		return false
	}
	return At(s.Snap[k], ev.index()) == ev.entry()
}

// FsmApply is B 478-491.
func (s *State) FsmApply(n string, ev *Event) (*State, bool) {
	if s.Ready.Has(n) && s.LateApply(s.idx(n), ev) {
		return s.clone(), true
	}
	if !s.Ready.Has(n) {
		return nil, false
	}
	k := s.idx(n)
	q := ev.index()
	if !(q > s.LastApplied[k] && q <= len(s.Log[k])) {
		return nil, false
	}
	if ev.entry().Type != "command" {
		return nil, false
	}
	if At(s.Log[k], q) != ev.entry() {
		return nil, false
	}
	if s.Skipped(k, q) {
		return nil, false
	}
	ns, ok := s.SeeCommit(s.clone(), k, ev.commit())
	if !ok {
		return nil, false
	}
	// Apply, k - lastApplied[n] times.
	if !(q <= ns.CommitIndex[k]) {
		return nil, false
	}
	ns.LastApplied = setInt(s.LastApplied, k, q)
	return ns, true
}

// ---------------------------------------------------------------------------------------------
// Snapshots (B 494-552).

// Installing is B 497-501.
func (s *State) Installing(k int, ev *Event) bool {
	if s.Pending[k] == nil {
		return false
	}
	m := *s.Pending[k]
	if !Installable(m) {
		return false
	}
	if len(m.Entries) != ev.index() {
		return false
	}
	return At(m.Entries, ev.index()).Term == ev.term()
}

// Replaces is B 506-509.
func (s *State) Replaces(n string, ev *Event) bool {
	if !(ev.e() == "snap.store" && ev.kind() == "install" && s.Ready.Has(n)) {
		return false
	}
	k := s.idx(n)
	if !s.Installing(k, ev) {
		return false
	}
	return !s.HasFirst(k, *s.Pending[k], ev.index())
}

// FirstDiff is B 512-515: the least q in 1..Len(m.entries)+1 satisfying its predicate (CHOOSE over
// an interval enumerates it in order).
func (s *State) FirstDiff(k int, m Fact) int {
	l := s.Log[k]
	for q := 1; q <= len(m.Entries)+1; q++ {
		p1 := q == len(m.Entries)+1 || q > len(l) || At(l, q).Term != At(m.Entries, q).Term
		if !p1 {
			continue
		}
		all := true
		for x := 1; x <= q-1; x++ {
			if !(x <= len(l) && At(l, x).Term == At(m.Entries, x).Term) {
				all = false
				break
			}
		}
		if all {
			return q
		}
	}
	evalError("CHOOSE with no element satisfying it (FirstDiff)")
	return 0
}

// SnapStore is B 517-552.
func (s *State) SnapStore(n string, ev *Event) (*State, bool) {
	if !s.Ready.Has(n) {
		return nil, false
	}
	k := s.idx(n)
	if ev.kind() == "install" {
		if !s.Installing(k, ev) {
			return nil, false
		}
		m := *s.Pending[k]
		var ns *State
		if s.Replaces(n, ev) {
			if !factsHas(s.Msgs, m) || m.Term != s.CurrentTerm[k] {
				return nil, false
			}
			if !(ev.index() > len(s.Snap[k]) && ev.index() > s.LastApplied[k]) {
				return nil, false
			}
			if !(s.FirstDiff(k, m) > len(s.Snap[k])) {
				return nil, false
			}
			ns = s.clone()
			ns.Log = setLog(s.Log, k, m.Entries)
			ns.Base = setInt(s.Base, k, ev.index())
			ns.Snap = setLog(s.Snap, k, m.Entries)
			ns.LastApplied = setInt(s.LastApplied, k, ev.index())
			ns.Confirmed = setConfirmed(s.Confirmed, k, Confirmed{Term: m.Term, Index: ev.index()})
		} else {
			var ok bool
			ns, ok = s.InstallSnapshot(k, m)
			if !ok {
				return nil, false
			}
		}
		pre := s.Pre(k)
		pre.Keep = 0
		pre.Suffix = s.Log[k]
		return s.Remember(ns, k, pre), true
	}
	// takeSnapshot: Apply up to its index (past the last command, or before it, since the state
	// is persisted later), after SeeCommit, then TakeSnapshot.
	q := ev.index()
	if q <= len(s.Snap[k]) {
		// Repeat snapshot at the same FSM state, or one finished after a newer install: no step.
		return s.clone(), true
	}
	if !(q <= len(s.Log[k]) && At(s.Log[k], q).Term == ev.term()) {
		return nil, false
	}
	if s.Skipped(k, q+1) {
		return nil, false
	}
	ns, ok := s.SeeCommit(s.clone(), k, ev.commit())
	if !ok {
		return nil, false
	}
	if !(q <= ns.CommitIndex[k]) {
		return nil, false
	}
	ns.LastApplied = setInt(s.LastApplied, k, Max(s.LastApplied[k], q))
	ns.Snap = setLog(s.Snap, k, s.Machine(k, q))
	return s.Remember(ns, k, s.Pre(k)), true
}

// Bind is B 554-566.
func (s *State) Bind(ev *Event) (*State, bool) {
	e := ev.e()
	if e == "boot" {
		return s.Boot(ev.node(), ev)
	}
	if e == "stable.set" {
		return s.StableSet(ev.node(), ev)
	}
	if e == "log.store" {
		return s.LogStore(ev.node(), ev)
	}
	if e == "log.delete" {
		return s.LogDelete(ev.node(), ev)
	}
	if e == "role" {
		return s.Role_(ev.node(), ev)
	}
	if e == "rpc.send" {
		return s.Send(ev.node(), ev)
	}
	if e == "rpc.reply" {
		return s.Reply(ev.node(), ev)
	}
	if e == "rpc.return" {
		return s.Return(ev)
	}
	if e == "fsm.apply" {
		return s.FsmApply(ev.node(), ev)
	}
	if e == "snap.store" {
		return s.SnapStore(ev.node(), ev)
	}
	if e == "rpc.fail" || e == "rpc.recv" {
		return s.clone(), true
	}
	// Includes Gap: the stream has a hole.
	return nil, false
}

// ---------------------------------------------------------------------------------------------
// Forgetting facts (B 569-629).

// Replied is B 580-596: ns with done' and pending' (from s, the state before the step).
func (s *State) Replied(ns *State, ev *Event) *State {
	out := ns.clone()
	e := ev.e()
	if e == "rpc.reply" && ev.kind() == "append" {
		k := s.pos(ev.node())
		if k >= 0 {
			out.Done = setDone(s.Done, k, Bump(s.Done[k], AppendFact(ev.src(), ev.node(), ev.req()), 0-1))
		}
	} else if e == "rpc.reply" && ev.kind() == "snapshot" && s.Pending[s.idx(ev.node())] != nil {
		k := s.idx(ev.node())
		out.Done = setDone(s.Done, k, Bump(s.Done[k], *s.Pending[k], 0-1))
	} else if e == "rpc.send" && (ev.kind() == "append" || ev.kind() == "heartbeat") {
		k := s.pos(ev.peer())
		if k >= 0 {
			out.Done = setDone(s.Done, k, Bump(s.Done[k], AppendFact(ev.node(), ev.peer(), ev.req()), 1))
		}
	} else if e == "rpc.send" && ev.kind() == "snapshot" && !s.Over(ev.req().term()) {
		k := s.pos(ev.peer())
		if k >= 0 {
			out.Done = setDone(s.Done, k, Bump(s.Done[k], AppendFact(ev.node(), ev.peer(), s.SnapReq(ev.req())), 1))
		}
	}
	if e == "rpc.recv" && ev.kind() == "append" {
		k := s.pos(ev.node())
		if k >= 0 {
			m := AppendFact(ev.src(), ev.node(), ev.req())
			out.Pending = setPending(s.Pending, k, &m)
		}
	} else if e == "rpc.recv" && ev.kind() == "snapshot" {
		k := s.pos(ev.node())
		if k >= 0 {
			// CHOOSE m \in SnapFacts(..) : TRUE, the least in TLC's order.
			fs := s.SnapFacts(ev.node(), ev.src(), ev.req())
			if len(fs) == 0 {
				out.Pending = setPending(s.Pending, k, nil)
			} else {
				best := fs[0]
				for _, f := range fs[1:] {
					if compareAppend(f, best) < 0 {
						best = f
					}
				}
				out.Pending = setPending(s.Pending, k, &best)
			}
		}
	} else if e == "rpc.reply" && (ev.kind() == "append" || ev.kind() == "snapshot") {
		out.Pending = setPending(s.Pending, s.pos(ev.node()), nil)
	} else if e == "boot" {
		out.Pending = setPending(s.Pending, s.pos(ev.node()), nil)
	}
	return out
}

// isGarbage is B 599-617's predicate for fact m.
func (s *State) isGarbage(m Fact) bool {
	if m.Type == "append" {
		k := s.idx(m.Dst)
		if s.Pending[k] != nil && s.Pending[k].Equal(m) {
			return false
		}
		return s.CurrentTerm[k] > m.Term || Count(s.Done[k], m) <= 0
	}
	if m.Type == "vote" {
		return s.Over(m.Term)
	}
	if m.Type == "grant" {
		return s.CurrentTerm[s.idx(m.Dst)] > m.Term
	}
	// Useless once the candidate reached that term.
	if m.Type == "prevote" {
		return s.CurrentTerm[s.idx(m.Src)] >= m.Term
	}
	if m.Type == "pregrant" {
		return s.CurrentTerm[s.idx(m.Dst)] >= m.Term
	}
	// No term; at most one per pair of nodes.
	if m.Type == "timeoutnow" {
		return false
	}
	if m.Type == "ack" {
		// Kept while a late leader commit (LedCommit) may need it: until the commit index covers
		// it and all its terms are over.
		if s.CommitIndex[s.idx(m.Dst)] >= m.Index {
			all := true
			for _, l := range s.Leaders {
				if l.Server == m.Dst && l.Term >= m.Term && !s.Over(l.Term) {
					all = false
					break
				}
			}
			if all {
				return true
			}
		}
		for _, a := range s.Msgs {
			if a.Type == "ack" && a.Src == m.Src && a.Dst == m.Dst && a.Term == m.Term && a.Index > m.Index {
				return true
			}
		}
		return false
	}
	evalError("a CASE with no arm true (Garbage)")
	return false
}

// Garbage is B 598-617.
func (s *State) Garbage() []Fact {
	var out []Fact
	for _, m := range s.Msgs {
		if s.isGarbage(m) {
			out = append(out, m)
		}
	}
	return out
}

// StaleLed is B 620.
func (s *State) StaleLed() []int {
	var out []int
	for _, p := range s.LedLog {
		if s.Over(p.T) {
			out = append(out, p.T)
		}
	}
	return out
}

// GCBatch is B 27.
const GCBatch = 32

// GCDue is GC's guard (B 623); Step requires its negation (B 766).
func (s *State) GCDue() bool {
	return len(s.Garbage()) >= GCBatch || len(s.StaleLed()) != 0
}

// GC is B 622-629, from a state where GCDue holds.
func (s *State) GC() *State {
	g := s.Garbage()
	stale := s.StaleLed()
	ns := s.clone()
	var ll TermLogs
	for _, p := range s.LedLog {
		if !intsHas(stale, p.T) {
			ll = append(ll, p)
		}
	}
	ns.LedLog = ll
	ns.Msgs = factsMinus(s.Msgs, g)
	ns.Done = make([][]DoneItem, len(s.Done))
	for k := range s.Done {
		var d []DoneItem
		for _, p := range s.Done[k] {
			if factsHas(ns.Msgs, p.M) {
				d = append(d, p)
			}
		}
		ns.Done[k] = d
	}
	return ns
}

func intsHas(s []int, x int) bool {
	for _, y := range s {
		if y == x {
			return true
		}
	}
	return false
}

// ---------------------------------------------------------------------------------------------
// Safety, step by step (B 632-712).

// Comparable is B 634.
func Comparable(a, b []Entry) bool { return IsPrefix(a, b) || IsPrefix(b, a) }

// Matching is B 636-638.
func Matching(a, b []Entry) bool {
	for k := 1; k <= Min(len(a), len(b)); k++ {
		if a[k-1].Term == b[k-1].Term {
			if a[k-1] != b[k-1] {
				return false
			}
			if k > 1 && a[k-2].Term != b[k-2].Term {
				return false
			}
		}
	}
	return true
}

// CommitRec is B 643-668's `<<length, leader term, by follower>>`: the commit a step makes.
type CommitRec struct {
	C        int
	T        int
	Follower bool
}

// LedRec is B 644 (a tuple: its components are evaluated when it is).
func (s *State) LedRec(k int, c int) CommitRec {
	return CommitRec{C: c, T: At(s.Log[k], c).Term, Follower: false}
}

// CommitRecOf is B 646-668 `CommitRec(n, ev)`.
func (s *State) CommitRecOf(n string, ev *Event) CommitRec {
	e := ev.e()
	if e == "rpc.send" && (ev.kind() == "heartbeat" || ev.kind() == "append") {
		if s.Over(ev.req().term()) {
			return CommitRec{}
		}
		if s.SendCommits(s.LedLog.Get(ev.req().term()), ev.req().commit(), ev.req().term()) {
			return s.LedRec(s.idx(n), ev.req().commit())
		}
		return CommitRec{}
	}
	if e == "rpc.send" && ev.kind() == "snapshot" {
		if s.Over(ev.req().term()) {
			return CommitRec{}
		}
		r := s.SnapReq(ev.req())
		if s.SendCommits(s.LedLog.Get(r.Term), r.Commit, r.Term) {
			return s.LedRec(s.idx(n), r.Commit)
		}
		return CommitRec{}
	}
	if e == "rpc.reply" {
		if !s.Ready.Has(n) || ev.kind() == "timeoutnow" || ev.commit() <= s.CommitIndex[s.idx(n)] {
			return CommitRec{}
		}
		if ev.kind() == "append" && ev.resp().success() && ev.commit() <= ev.req().commit() {
			return CommitRec{C: ev.commit(), T: ev.req().term(), Follower: true}
		}
		if ev.kind() == "snapshot" && ev.resp().success() && ev.commit() <= ev.req().index() {
			return CommitRec{C: ev.commit(), T: ev.req().term(), Follower: true}
		}
		return s.LedRec(s.idx(n), ev.commit())
	}
	if e == "fsm.apply" && s.Ready.Has(n) && s.LateApply(s.idx(n), ev) {
		return CommitRec{}
	}
	if (e == "fsm.apply" || e == "snap.store") && (e != "snap.store" || ev.kind() == "take") {
		k := s.idx(n)
		if ev.commit() <= s.CommitIndex[k] {
			return CommitRec{}
		}
		if s.ApplyFollows(k, ev.commit()) {
			if s.Pending[k] == nil {
				evalError("<<>>[1] (pending, CommitRec)")
			}
			return CommitRec{C: ev.commit(), T: s.Pending[k].Term, Follower: true}
		}
		return s.LedRec(k, ev.commit())
	}
	return CommitRec{}
}

// Track is B 670-712: ns (the successor so far) with chain', termLen', srvLen' and viol'.
func (s *State) Track(ns *State, n string, ev *Event) *State {
	rec := s.CommitRecOf(n, ev)
	k := s.idx(n)
	adv := rec.C > 0
	var newC []Entry
	if adv {
		newC = SubSeq(ns.Log[k], 1, rec.C)
	}
	ct := rec.T
	restarted := ev.e() == "boot"
	out := ns.clone()
	if adv && len(newC) > len(s.Chain) {
		out.Chain = newC
	} else {
		out.Chain = s.Chain
	}
	if adv {
		old := 0
		if s.TermLen.Has(ct) {
			old = s.TermLen.Get(ct)
		}
		out.TermLen = s.TermLen.With(ct, Max(old, len(newC)))
		out.SrvLen = setInt(s.SrvLen, k, Max(s.SrvLen[k], len(newC)))
	} else {
		out.TermLen = s.TermLen
		out.SrvLen = s.SrvLen
	}
	v := s.Viol
	if adv && !Comparable(s.Chain, newC) {
		v = SetAdd(v, "CommitSafety")
	}
	// Each apply is compared with chain, which covers the commit index, so two differing applies
	// at one index cannot both pass.
	if ev.e() == "fsm.apply" && !(ev.index() <= len(out.Chain) && At(out.Chain, ev.index()) == ev.entry()) {
		v = SetAdd(v, "StateMachineSafety")
	}
	lc := false
	if adv {
		for j := range s.Cfg.Server {
			if out.Role[j] == Leader && ct < out.CurrentTerm[j] && !IsPrefix(newC, out.Log[j]) {
				lc = true
				break
			}
		}
	}
	if !lc && s.Role[k] != Leader && out.Role[k] == Leader { // won
		for _, x := range s.TermLen {
			if x.T < out.CurrentTerm[k] && !IsPrefix(SubSeq(s.Chain, 1, x.V), out.Log[k]) {
				lc = true
				break
			}
		}
	}
	if lc {
		v = SetAdd(v, "LeaderCompleteness")
	}
	logChanged := !EntriesEqual(out.Log[k], s.Log[k])
	if logChanged {
		for b := range s.Cfg.Server {
			if b != k && !Matching(out.Log[k], s.Log[b]) {
				v = SetAdd(v, "LogMatching")
				break
			}
		}
	}
	if (logChanged || adv) && !IsPrefix(SubSeq(out.Chain, 1, out.SrvLen[k]), out.Log[k]) {
		v = SetAdd(v, "CommittedEntriesPreserved")
	}
	if !restarted && out.CurrentTerm[k] < s.CurrentTerm[k] {
		v = SetAdd(v, "TermMonotonic")
	}
	if adv && rec.Follower && rec.C > out.Confirmed[k].Index {
		v = SetAdd(v, "CommitBeyondConfirmed")
	}
	// Snapshot properties.
	if !IsPrefix(out.Snap[k], out.Log[k]) {
		v = SetAdd(v, "SnapshotWithinLog")
	}
	if !EntriesEqual(out.Snap[k], s.Snap[k]) && !IsPrefix(out.Snap[k], out.Chain) {
		v = SetAdd(v, "SnapshotCommitted")
	}
	if out.Base[k] > len(out.Snap[k]) {
		v = SetAdd(v, "BaseWithinSnapshot")
	}
	if !restarted && out.LastApplied[k] < s.LastApplied[k] {
		v = SetAdd(v, "AppliedMonotonic")
	}
	out.Viol = v
	return out
}

// ---------------------------------------------------------------------------------------------
// Notes (B 729-763).

// Electing is B 731-733.
func (s *State) Electing(n string, ev *Event) bool {
	return ev.e() == "stable.set" && ev.key() == "CurrentTerm" && s.Ready.Has(n) &&
		s.Role[s.idx(n)] == Candidate && ev.value().int() == s.CurrentTerm[s.idx(n)]+1
}

// Notes is B 761-763 (TransferNotes, B 735-742, and SnapshotNotes, B 746-759): the coverage notes
// of the step, in the order of their names.
func (s *State) Notes(n string, ev *Event) Set {
	var out Set
	e := ev.e()
	if e == "rpc.send" && ev.kind() == "timeoutnow" && s.Role[s.idx(n)] != Leader {
		out = SetAdd(out, "T-timeoutnow-late")
	}
	if e == "role" && ev.role() == "candidate" && s.Tn.Has(n) && s.Ready.Has(n) && s.Role[s.idx(n)] == Leader {
		out = SetAdd(out, "T-timeoutnow-to-leader")
	}
	if s.Electing(n, ev) && s.Transfer[s.idx(n)] {
		out = SetAdd(out, "T-transfer-election")
	}
	if s.Electing(n, ev) && s.Cfg.PreVote && !s.Transfer[s.idx(n)] {
		out = SetAdd(out, "P-prevote-election")
	}
	if e == "snap.store" && ev.kind() == "take" && ev.index() > len(s.Snap[s.idx(n)]) {
		out = SetAdd(out, "S-snapshot-taken")
	}
	if e == "log.delete" && s.Ready.Has(n) && s.Junk[s.idx(n)] <= 0 && ev.to() > s.Base[s.idx(n)] &&
		ev.from() <= s.Base[s.idx(n)]+1 {
		out = SetAdd(out, "S-log-compacted")
	}
	if e == "snap.store" && ev.kind() == "install" {
		out = SetAdd(out, "S-snapshot-installed")
		if s.Replaces(n, ev) {
			out = SetAdd(out, "S-snapshot-replaces-log")
		}
	}
	if e == "boot" && s.Ready.Has(n) && BootSnapIndex(ev) > 0 {
		out = SetAdd(out, "S-restart-from-snapshot")
	}
	if e == "rpc.reply" && ev.kind() == "append" && !ev.resp().success() && s.Ready.Has(n) {
		k := s.idx(n)
		if ev.req().term() == s.CurrentTerm[k] && len(s.Snap[k]) != 0 && ev.req().prevLogIndex() == len(s.Snap[k]) &&
			ev.req().prevLogTerm() == At(s.Snap[k], len(s.Snap[k])).Term {
			out = SetAdd(out, "S-rejected-after-snapshot")
		}
	}
	return out
}

// ---------------------------------------------------------------------------------------------
// The step (B 765-790).

// Step is B 765-790 for event ev (StreamEvent(i)), from a state where GC is not due: its
// successor and the step's notes (coverage notes, then the names of the properties it violated),
// or false where no successor takes ev.
func (s *State) Step(ev *Event) (*State, Set, bool) {
	if ev.e() == "End" {
		return nil, nil, false
	}
	ns, ok := s.Bind(ev)
	if !ok {
		return nil, nil, false
	}
	n := ev.node()
	ns = s.Replied(ns, ev)
	ns = s.Track(ns, n, ev)
	// tn'
	e := ev.e()
	if e == "rpc.recv" && ev.kind() == "timeoutnow" {
		ns.Tn = SetAdd(s.Tn, n)
	} else if e == "role" && ev.role() == "candidate" {
		ns.Tn = SetRemove(s.Tn, n)
	} else if e == "rpc.reply" && ev.kind() == "timeoutnow" {
		ns.Tn = SetRemove(s.Tn, n)
	} else if e == "boot" {
		ns.Tn = SetRemove(s.Tn, n)
	} else {
		ns.Tn = s.Tn
	}
	// junk'
	k := s.idx(n)
	if s.Replaces(n, ev) && len(s.Log[k]) >= ev.index() {
		ns.Junk = setInt(s.Junk, k, len(s.Log[k]))
	} else if e == "log.delete" && s.Junk[k] > 0 && ev.to() == s.Junk[k] {
		ns.Junk = setInt(s.Junk, k, 0-s.Junk[k])
	} else if e == "boot" {
		j := 0
		if s.Junk[k] != 0 && BootSnapIndex(ev) == len(s.Snap[k]) && ev.lastIndex() == s.JunkAt(k) {
			j = s.JunkAt(k)
		}
		ns.Junk = setInt(s.Junk, k, j)
	} else {
		ns.Junk = s.Junk
	}
	notes := s.Notes(n, ev)
	// Name each property violated at this step.
	notes = notes.Union(ns.Viol.Minus(s.Viol))
	ns.I = s.I + 1
	return ns, notes, true
}
