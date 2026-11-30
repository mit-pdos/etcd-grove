package check

// The operators and actions of HashicorpRaft.tla (M) the binding uses. Those that read the
// model's variables are methods of State, evaluated in that state; a node is given by its position
// k in Cfg.Server (State.idx, where the TLA+ first applies a function to it). An action returns its
// successor and true, or (nil, false) where the TLA+ action is false.

// IsQuorum is M 71 `IsQuorum(S) == Cardinality(S) * 2 > Cardinality(Server)`.
func (s *State) IsQuorum(set Set) bool { return len(set)*2 > len(s.Cfg.Server) }

// LastTerm is M 74.
func (s *State) LastTerm(k int) int { return TermAt(s.Log[k], len(s.Log[k])) }

// name is the server at position k.
func (s *State) name(k int) string { return s.Cfg.Server[k] }

// BecomeCandidate is M 100-102.
func (s *State) BecomeCandidate(k int) *State {
	ns := s.clone()
	ns.Role = setStr(s.Role, k, Candidate)
	return ns
}

// BecomeFollower is M 104-107.
func (s *State) BecomeFollower(k int) *State {
	ns := s.clone()
	ns.Role = setStr(s.Role, k, Follower)
	ns.Transfer = setBool(s.Transfer, k, false)
	return ns
}

// UpToDate is M 114-116, for a request m (a vote or pre-vote fact) and node k.
func (s *State) UpToDate(m Fact, k int) bool {
	return m.LastLogTerm > s.LastTerm(k) ||
		(m.LastLogTerm == s.LastTerm(k) && m.LastLogIndex >= len(s.Log[k]))
}

// PreVoteRequest is M 118-120.
func (s *State) PreVoteRequest(k int, t int) Fact {
	return Fact{Type: "prevote", Src: s.name(k), Term: t, LastLogIndex: len(s.Log[k]), LastLogTerm: s.LastTerm(k)}
}

// SendPreVote is M 124-128.
func (s *State) SendPreVote(k int) (*State, bool) {
	if !s.Cfg.PreVote {
		return nil, false
	}
	if s.Role[k] != Candidate {
		return nil, false
	}
	ns := s.clone()
	ns.Msgs = factsAdd(s.Msgs, s.PreVoteRequest(k, s.CurrentTerm[k]+1))
	return ns, true
}

// PreGranted is M 140-142.
func (s *State) PreGranted(k int) Set {
	i := s.name(k)
	out := Set{i}
	for _, j := range s.Cfg.Server {
		if j != i && factsHas(s.Msgs, Fact{Type: "pregrant", Src: j, Dst: i, Term: s.CurrentTerm[k] + 1}) {
			out = SetAdd(out, j)
		}
	}
	return out
}

// SendTimeoutNow is M 146-150 (i at position k, j a name).
func (s *State) SendTimeoutNow(k int, j string) (*State, bool) {
	i := s.name(k)
	led := false
	for _, l := range s.Leaders {
		if l.Server == i {
			led = true
		}
	}
	if !led {
		return nil, false
	}
	if j == i {
		return nil, false
	}
	ns := s.clone()
	ns.Msgs = factsAdd(s.Msgs, Fact{Type: "timeoutnow", Src: i, Dst: j})
	return ns, true
}

// TimeoutNow is M 154-158.
func (s *State) TimeoutNow(k int) (*State, bool) {
	j := s.name(k)
	found := false
	for _, m := range s.Msgs {
		if m.Type == "timeoutnow" && m.Dst == j {
			found = true
		}
	}
	if !found {
		return nil, false
	}
	ns := s.clone()
	ns.Role = setStr(s.Role, k, Candidate)
	ns.Transfer = setBool(s.Transfer, k, true)
	return ns, true
}

// MayStartElection is M 161.
func (s *State) MayStartElection(k int) bool {
	// An action's disjuncts are all explored by TLC; none of these can raise an error.
	return !s.Cfg.PreVote || s.Transfer[k] || s.IsQuorum(s.PreGranted(k))
}

// VoteRequest is M 166-168.
func (s *State) VoteRequest(k int, t int) Fact {
	return Fact{Type: "vote", Src: s.name(k), Term: t, LastLogIndex: len(s.Log[k]), LastLogTerm: s.LastTerm(k)}
}

// StartElection is M 171-177.
func (s *State) StartElection(k int) (*State, bool) {
	if s.Role[k] != Candidate {
		return nil, false
	}
	if !s.MayStartElection(k) {
		return nil, false
	}
	ns := s.clone()
	ns.CurrentTerm = setInt(s.CurrentTerm, k, s.CurrentTerm[k]+1)
	ns.Msgs = factsAdd(s.Msgs, s.VoteRequest(k, s.CurrentTerm[k]+1))
	ns.Transfer = setBool(s.Transfer, k, false)
	return ns, true
}

// AdoptTerm is M 180-186.
func (s *State) AdoptTerm(k int, t int) (*State, bool) {
	if !(t > s.CurrentTerm[k]) {
		return nil, false
	}
	some := false
	for j := range s.Cfg.Server {
		if j != k && s.CurrentTerm[j] >= t {
			some = true
		}
	}
	if !some {
		return nil, false
	}
	ns := s.clone()
	ns.CurrentTerm = setInt(s.CurrentTerm, k, t)
	ns.Role = setStr(s.Role, k, Follower)
	ns.Transfer = setBool(s.Transfer, k, false)
	return ns, true
}

// MayVote is M 190-193.
func (s *State) MayVote(k int, c string) bool {
	found := false
	for _, m := range s.Msgs {
		if m.Type == "vote" && m.Src == c && m.Term == s.CurrentTerm[k] && s.UpToDate(m, k) {
			found = true
		}
	}
	return found
}

// SetVoteFor is M 197-201.
func (s *State) SetVoteFor(k int, c string) (*State, bool) {
	if s.VoteTerm[k] == s.CurrentTerm[k] {
		return nil, false
	}
	if !s.MayVote(k, c) {
		return nil, false
	}
	ns := s.clone()
	ns.VoteFor = setStr(s.VoteFor, k, c)
	return ns, true
}

// SetVoteTerm is M 205-211.
func (s *State) SetVoteTerm(k int) (*State, bool) {
	if s.VoteTerm[k] == s.CurrentTerm[k] {
		return nil, false
	}
	if s.VoteFor[k] == s.Cfg.Nil {
		return nil, false
	}
	if !s.MayVote(k, s.VoteFor[k]) {
		return nil, false
	}
	ns := s.clone()
	ns.VoteTerm = setInt(s.VoteTerm, k, s.CurrentTerm[k])
	ns.Votes = votesAdd(s.Votes, VoteRec{Voter: s.name(k), Term: s.CurrentTerm[k], Cand: s.VoteFor[k]})
	return ns, true
}

// Granted is M 223-226.
func (s *State) Granted(k int) Set {
	i := s.name(k)
	var out Set
	for _, j := range s.Cfg.Server {
		if j != i && factsHas(s.Msgs, Fact{Type: "grant", Src: j, Dst: i, Term: s.CurrentTerm[k]}) {
			out = SetAdd(out, j)
		}
	}
	if votesHas(s.Votes, VoteRec{Voter: i, Term: s.CurrentTerm[k], Cand: i}) {
		out = SetAdd(out, i)
	}
	return out
}

// BecomeLeader is M 228-234.
func (s *State) BecomeLeader(k int) (*State, bool) {
	if s.Role[k] != Candidate {
		return nil, false
	}
	if !s.IsQuorum(s.Granted(k)) {
		return nil, false
	}
	ns := s.clone()
	ns.Role = setStr(s.Role, k, Leader)
	ns.Leaders = leadersAdd(s.Leaders, LeaderRec{Server: s.name(k), Term: s.CurrentTerm[k]})
	ns.LedLog = s.LedLog.With(s.CurrentTerm[k], s.Log[k])
	ns.Transfer = setBool(s.Transfer, k, false)
	return ns, true
}

// LeaderAppend is M 241-247.
func (s *State) LeaderAppend(k int, es []Entry) (*State, bool) {
	if s.Role[k] != Leader {
		return nil, false
	}
	if !(len(es) > 0) {
		return nil, false
	}
	for q := 1; q <= len(es); q++ {
		if es[q-1].Term != s.CurrentTerm[k] {
			return nil, false
		}
	}
	ns := s.clone()
	ns.Log = setLog(s.Log, k, Concat(s.Log[k], es))
	ns.LedLog = s.LedLog.With(s.CurrentTerm[k], Concat(s.Log[k], es))
	return ns, true
}

// Acked is M 275-278 (i at position k).
func (s *State) Acked(k int, t int, c int) Set {
	i := s.name(k)
	out := Set{i}
	for _, j := range s.Cfg.Server {
		if j == i {
			continue
		}
		for _, a := range s.Msgs {
			if a.Type == "ack" && a.Src == j && a.Dst == i && a.Term == t && a.Index >= c {
				out = SetAdd(out, j)
				break
			}
		}
	}
	return out
}

// PrevOk is M 299-303.
func (s *State) PrevOk(k int, m Fact) bool {
	if m.PrevLogIndex == 0 {
		return true
	}
	return m.PrevLogIndex <= len(s.Log[k]) && At(s.Log[k], m.PrevLogIndex).Term == m.PrevLogTerm
}

// HasFirst is M 305-308.
func (s *State) HasFirst(k int, m Fact, n int) bool {
	for q := 1; q <= n; q++ {
		if !(m.PrevLogIndex+q <= len(s.Log[k])) {
			return false
		}
		if At(s.Log[k], m.PrevLogIndex+q).Term != At(m.Entries, q).Term {
			return false
		}
	}
	return true
}

// DeleteSuffix is M 313-325 (j at position k).
func (s *State) DeleteSuffix(k int, m Fact, q int) (*State, bool) {
	if !(factsHas(s.Msgs, m) && m.Type == "append" && m.Dst == s.name(k)) {
		return nil, false
	}
	if m.Term != s.CurrentTerm[k] {
		return nil, false
	}
	if !s.PrevOk(k, m) {
		return nil, false
	}
	if !(1 <= q && q <= len(m.Entries)) {
		return nil, false
	}
	if !s.HasFirst(k, m, q-1) {
		return nil, false
	}
	if !(m.PrevLogIndex+q <= len(s.Log[k])) {
		return nil, false
	}
	if At(s.Log[k], m.PrevLogIndex+q).Term == At(m.Entries, q).Term {
		return nil, false
	}
	// Patch R4: entries covered by the snapshot are not compared.
	if !(m.PrevLogIndex+q > len(s.Snap[k])) {
		return nil, false
	}
	ns := s.clone()
	ns.Log = setLog(s.Log, k, SubSeq(s.Log[k], 1, m.PrevLogIndex+q-1))
	ns.Confirmed = setConfirmed(s.Confirmed, k, Confirmed{Term: m.Term, Index: m.PrevLogIndex + q - 1})
	return ns, true
}

// StoreEntries is M 328-338 (j at position k).
func (s *State) StoreEntries(k int, m Fact, q int) (*State, bool) {
	if !(factsHas(s.Msgs, m) && m.Type == "append" && m.Dst == s.name(k)) {
		return nil, false
	}
	if m.Term != s.CurrentTerm[k] {
		return nil, false
	}
	if !s.PrevOk(k, m) {
		return nil, false
	}
	if !(1 <= q && q <= len(m.Entries)) {
		return nil, false
	}
	if !s.HasFirst(k, m, q-1) {
		return nil, false
	}
	if m.PrevLogIndex+q != len(s.Log[k])+1 {
		return nil, false
	}
	ns := s.clone()
	ns.Log = setLog(s.Log, k, Concat(s.Log[k], SubSeq(m.Entries, q, len(m.Entries))))
	ns.Confirmed = setConfirmed(s.Confirmed, k, Confirmed{Term: m.Term, Index: m.PrevLogIndex + len(m.Entries)})
	return ns, true
}

// CompactLog is M 370-374.
func (s *State) CompactLog(k int, b int) (*State, bool) {
	if !(b > s.Base[k]) {
		return nil, false
	}
	if !(b <= len(s.Snap[k])) {
		return nil, false
	}
	ns := s.clone()
	ns.Base = setInt(s.Base, k, b)
	return ns, true
}

// Installable is M 378-379.
func Installable(m Fact) bool {
	return m.Type == "append" && m.PrevLogIndex == 0 && len(m.Entries) >= 1 && m.Commit >= len(m.Entries)
}

// Machine is M 382.
func (s *State) Machine(k int, n int) []Entry {
	return Concat(s.Snap[k], SubSeq(s.Log[k], len(s.Snap[k])+1, n))
}

// InstallSnapshot is M 397-407 (j at position k).
func (s *State) InstallSnapshot(k int, m Fact) (*State, bool) {
	if !s.Cfg.Snapshots {
		return nil, false
	}
	if !(factsHas(s.Msgs, m) && Installable(m) && m.Dst == s.name(k)) {
		return nil, false
	}
	if m.Term != s.CurrentTerm[k] {
		return nil, false
	}
	if !(len(m.Entries) > len(s.Snap[k])) {
		return nil, false
	}
	if !(len(m.Entries) > s.LastApplied[k]) {
		return nil, false
	}
	if !s.HasFirst(k, m, len(m.Entries)) {
		return nil, false
	}
	ns := s.clone()
	ns.Snap = setLog(s.Snap, k, m.Entries)
	ns.LastApplied = setInt(s.LastApplied, k, len(m.Entries))
	return ns, true
}

// Restart is M 421-426.
func (s *State) Restart(k int) *State {
	ns := s.clone()
	ns.Role = setStr(s.Role, k, Follower)
	ns.CommitIndex = setInt(s.CommitIndex, k, 0)
	ns.LastApplied = setInt(s.LastApplied, k, len(s.Snap[k]))
	ns.Transfer = setBool(s.Transfer, k, false)
	return ns
}

// ElectionSafety is M 461-462.
func (s *State) ElectionSafety() bool {
	for _, a := range s.Leaders {
		for _, b := range s.Leaders {
			if a.Term == b.Term && a.Server != b.Server {
				return false
			}
		}
	}
	return true
}

// OneVotePerTerm is M 465-466.
func (s *State) OneVotePerTerm() bool {
	for _, a := range s.Votes {
		for _, b := range s.Votes {
			if a.Voter == b.Voter && a.Term == b.Term && a.Cand != b.Cand {
				return false
			}
		}
	}
	return true
}
