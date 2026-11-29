/-
Lean-first (no Rocq counterpart).

# Antithesis's TLA+ model of hashicorp raft in Lean: the operators and actions of `HashicorpRaft.tla`

The operators and actions of `HashicorpRaft.tla` (M) the binding uses (Go: `raft.go`), as methods
of `State` evaluated in that state; a node is given by its position `k` in `cfg.server` (found by
`State.idx` where the TLA+ first applies a function to it). An action is `some` successor, or
`none` where the TLA+ action is false (Go: `(nil, false)`); it is in `EvalM` where the Go can raise
an evaluation error (`At`, `SubSeq`). See `Types.lean` for the conventions.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Types

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- M 71 `IsQuorum(S) == Cardinality(S) * 2 > Cardinality(Server)` (Go: `State.IsQuorum`). -/
def State.isQuorum (s : State) (set : SSet) : Bool := decide (set.length * 2 > s.cfg.server.length)

/-- M 74 `LastTerm(i) == TermAt(log[i], Len(log[i]))` (Go: `State.LastTerm`). -/
def State.lastTerm (s : State) (k : Nat) : Int := termAt (s.log[k]!) (s.log[k]!).length

/-- The server at position `k` (Go: `State.name`). -/
def State.name (s : State) (k : Nat) : Str := s.cfg.server[k]!

/-- M 100-102 `BecomeCandidate(i)` (Go: `State.BecomeCandidate`). -/
def State.becomeCandidate (s : State) (k : Nat) : State :=
  { s with role := setStr s.role k candidate }

/-- M 104-107 `BecomeFollower(i)` (Go: `State.BecomeFollower`). -/
def State.becomeFollower (s : State) (k : Nat) : State :=
  { s with role := setStr s.role k follower, transfer := setBool s.transfer k false }

/-- M 114-116 `UpToDate(m, i)`, for a vote or pre-vote request `m` (Go: `State.UpToDate`). -/
def State.upToDate (s : State) (m : Fact) (k : Nat) : Bool :=
  decide (m.lastLogTerm > s.lastTerm k) ||
    (m.lastLogTerm == s.lastTerm k && decide (m.lastLogIndex ≥ (s.log[k]!).length))

/-- M 118-120 `PreVoteRequest(i, t)` (Go: `State.PreVoteRequest`). -/
def State.preVoteRequest (s : State) (k : Nat) (t : Int) : Fact :=
  { type := go!"prevote", src := s.name k, term := t, lastLogIndex := (s.log[k]!).length,
    lastLogTerm := s.lastTerm k }

/-- M 124-128 `SendPreVote(i)` (Go: `State.SendPreVote`). -/
def State.sendPreVote (s : State) (k : Nat) : Option State :=
  if !s.cfg.preVote then none
  else if s.role[k]! != candidate then none
  else some { s with msgs := factsAdd s.msgs (s.preVoteRequest k (s.currentTerm[k]! + 1)) }

/-- M 140-142 `PreGranted(i)`: `i` and the servers with a pre-grant to `i` for its next term
(Go: `State.PreGranted`). -/
def State.preGranted (s : State) (k : Nat) : SSet :=
  let i := s.name k
  s.cfg.server.foldl (fun out j =>
    if j != i && factsHas s.msgs
        { type := go!"pregrant", src := j, dst := i, term := s.currentTerm[k]! + 1 }
    then setAdd out j else out) [i]

/-- M 146-150 `SendTimeoutNow(i, j)`, `i` at position `k`, `j` a name (Go:
`State.SendTimeoutNow`). -/
def State.sendTimeoutNow (s : State) (k : Nat) (j : Str) : Option State :=
  let i := s.name k
  let led := s.leaders.any (fun l => l.server == i)
  if !led then none
  else if j == i then none
  else some { s with msgs := factsAdd s.msgs { type := go!"timeoutnow", src := i, dst := j } }

/-- M 154-158 `TimeoutNow(j)` (Go: `State.TimeoutNow`). -/
def State.timeoutNow (s : State) (k : Nat) : Option State :=
  let j := s.name k
  let found := s.msgs.any (fun m => m.type == go!"timeoutnow" && m.dst == j)
  if !found then none
  else some { s with role := setStr s.role k candidate, transfer := setBool s.transfer k true }

/-- M 161 `MayStartElection(i)` (Go: `State.MayStartElection`). -/
def State.mayStartElection (s : State) (k : Nat) : Bool :=
  !s.cfg.preVote || s.transfer[k]! || s.isQuorum (s.preGranted k)

/-- M 166-168 `VoteRequest(i, t)` (Go: `State.VoteRequest`). -/
def State.voteRequest (s : State) (k : Nat) (t : Int) : Fact :=
  { type := go!"vote", src := s.name k, term := t, lastLogIndex := (s.log[k]!).length,
    lastLogTerm := s.lastTerm k }

/-- M 171-177 `StartElection(i)` (Go: `State.StartElection`). -/
def State.startElection (s : State) (k : Nat) : Option State :=
  if s.role[k]! != candidate then none
  else if !s.mayStartElection k then none
  else some { s with
    currentTerm := setInt s.currentTerm k (s.currentTerm[k]! + 1),
    msgs := factsAdd s.msgs (s.voteRequest k (s.currentTerm[k]! + 1)),
    transfer := setBool s.transfer k false }

/-- M 180-186 `AdoptTerm(i, t)`: some other server is at `t` or above (Go: `State.AdoptTerm`). -/
def State.adoptTerm (s : State) (k : Nat) (t : Int) : Option State :=
  if !(decide (t > s.currentTerm[k]!)) then none
  else
    let some_ := (List.range s.cfg.server.length).any (fun j => j != k && decide (s.currentTerm[j]! ≥ t))
    if !some_ then none
    else some { s with
      currentTerm := setInt s.currentTerm k t, role := setStr s.role k follower,
      transfer := setBool s.transfer k false }

/-- M 190-193 `MayVote(i, c)` (Go: `State.MayVote`). -/
def State.mayVote (s : State) (k : Nat) (c : Str) : Bool :=
  s.msgs.any (fun m => m.type == go!"vote" && m.src == c && m.term == s.currentTerm[k]! && s.upToDate m k)

/-- M 197-201 `SetVoteFor(i, c)` (Go: `State.SetVoteFor`). -/
def State.setVoteFor (s : State) (k : Nat) (c : Str) : Option State :=
  if s.voteTerm[k]! == s.currentTerm[k]! then none
  else if !s.mayVote k c then none
  else some { s with voteFor := setStr s.voteFor k c }

/-- M 205-211 `SetVoteTerm(i)` (Go: `State.SetVoteTerm`). -/
def State.setVoteTerm (s : State) (k : Nat) : Option State :=
  if s.voteTerm[k]! == s.currentTerm[k]! then none
  else if s.voteFor[k]! == s.cfg.nil then none
  else if !s.mayVote k (s.voteFor[k]!) then none
  else some { s with
    voteTerm := setInt s.voteTerm k (s.currentTerm[k]!),
    votes := votesAdd s.votes { voter := s.name k, term := s.currentTerm[k]!, cand := s.voteFor[k]! } }

/-- M 223-226 `Granted(i)`: the servers with a grant to `i` in its term, and `i` if it voted for
itself (Go: `State.Granted`). -/
def State.granted (s : State) (k : Nat) : SSet :=
  let i := s.name k
  let out := s.cfg.server.foldl (fun out j =>
    if j != i && factsHas s.msgs { type := go!"grant", src := j, dst := i, term := s.currentTerm[k]! }
    then setAdd out j else out) []
  if votesHas s.votes { voter := i, term := s.currentTerm[k]!, cand := i } then setAdd out i else out

/-- M 228-234 `BecomeLeader(i)` (Go: `State.BecomeLeader`). -/
def State.becomeLeader (s : State) (k : Nat) : Option State :=
  if s.role[k]! != candidate then none
  else if !s.isQuorum (s.granted k) then none
  else some { s with
    role := setStr s.role k leader,
    leaders := leadersAdd s.leaders { server := s.name k, term := s.currentTerm[k]! },
    ledLog := s.ledLog.with (s.currentTerm[k]!) (s.log[k]!),
    transfer := setBool s.transfer k false }

/-- M 241-247 `LeaderAppend(i, es)` (Go: `State.LeaderAppend`). -/
def State.leaderAppend (s : State) (k : Nat) (es : List Entry) : Option State :=
  if s.role[k]! != leader then none
  else if !(decide (es.length > 0)) then none
  else if !es.all (fun e => e.term == s.currentTerm[k]!) then none
  else some { s with
    log := setLog s.log k (concat (s.log[k]!) es),
    ledLog := s.ledLog.with (s.currentTerm[k]!) (concat (s.log[k]!) es) }

/-- M 275-278 `Acked(i, t, c)`: `i` and the servers with an ack to `i` in term `t` at `c` or
above (Go: `State.Acked`). -/
def State.acked (s : State) (k : Nat) (t c : Int) : SSet :=
  let i := s.name k
  s.cfg.server.foldl (fun out j =>
    if j == i then out
    else if s.msgs.any (fun a => a.type == go!"ack" && a.src == j && a.dst == i && a.term == t &&
        decide (a.index ≥ c))
    then setAdd out j else out) [i]

/-- M 299-303 `PrevOk(j, m)` (Go: `State.PrevOk`). -/
def State.prevOk (s : State) (k : Nat) (m : Fact) : EvalM Bool :=
  if m.prevLogIndex == 0 then pure true
  else andM (pure (decide (m.prevLogIndex ≤ (s.log[k]!).length)))
    (do pure ((← atE (s.log[k]!) m.prevLogIndex).term == m.prevLogTerm))

/-- The loop of `HasFirst` over `q` (Go: `State.HasFirst`'s `for`), stopping at the first `q`
that fails. -/
def State.hasFirstLoop (s : State) (k : Nat) (m : Fact) : List Int → EvalM Bool
  | [] => pure true
  | q :: qs => do
    if !(decide (m.prevLogIndex + q ≤ (s.log[k]!).length)) then return false
    if (← atE (s.log[k]!) (m.prevLogIndex + q)).term != (← atE m.entries q).term then return false
    s.hasFirstLoop k m qs

/-- M 305-308 `HasFirst(j, m, n)`: for `q` in `1..n`, `m.prevLogIndex + q <= Len(log[j])` and the
terms agree (Go: `State.HasFirst`). -/
def State.hasFirst (s : State) (k : Nat) (m : Fact) (n : Int) : EvalM Bool :=
  s.hasFirstLoop k m ((List.range n.toNat).map (fun (q : Nat) => (q : Int) + 1))

/-- M 313-325 `DeleteSuffix(j, m, q)`, `j` at position `k` (Go: `State.DeleteSuffix`). -/
def State.deleteSuffix (s : State) (k : Nat) (m : Fact) (q : Int) : EvalM (Option State) := do
  if !(factsHas s.msgs m && m.type == go!"append" && m.dst == s.name k) then return none
  if m.term != s.currentTerm[k]! then return none
  if !(← s.prevOk k m) then return none
  if !(decide (1 ≤ q ∧ q ≤ m.entries.length)) then return none
  if !(← s.hasFirst k m (q - 1)) then return none
  if !(decide (m.prevLogIndex + q ≤ (s.log[k]!).length)) then return none
  if (← atE (s.log[k]!) (m.prevLogIndex + q)).term == (← atE m.entries q).term then return none
  -- Patch R4: entries covered by the snapshot are not compared.
  if !(decide (m.prevLogIndex + q > (s.snap[k]!).length)) then return none
  let l ← subSeq (s.log[k]!) 1 (m.prevLogIndex + q - 1)
  return some { s with
    log := setLog s.log k l,
    confirmed := setConfirmed s.confirmed k { term := m.term, index := m.prevLogIndex + q - 1 } }

/-- M 328-338 `StoreEntries(j, m, q)`, `j` at position `k` (Go: `State.StoreEntries`). -/
def State.storeEntries (s : State) (k : Nat) (m : Fact) (q : Int) : EvalM (Option State) := do
  if !(factsHas s.msgs m && m.type == go!"append" && m.dst == s.name k) then return none
  if m.term != s.currentTerm[k]! then return none
  if !(← s.prevOk k m) then return none
  if !(decide (1 ≤ q ∧ q ≤ m.entries.length)) then return none
  if !(← s.hasFirst k m (q - 1)) then return none
  if m.prevLogIndex + q != (s.log[k]!).length + 1 then return none
  let es ← subSeq m.entries q m.entries.length
  return some { s with
    log := setLog s.log k (concat (s.log[k]!) es),
    confirmed := setConfirmed s.confirmed k
      { term := m.term, index := m.prevLogIndex + m.entries.length } }

/-- M 370-374 `CompactLog(i, b)` (Go: `State.CompactLog`). -/
def State.compactLog (s : State) (k : Nat) (b : Int) : Option State :=
  if !(decide (b > s.base[k]!)) then none
  else if !(decide (b ≤ (s.snap[k]!).length)) then none
  else some { s with base := setInt s.base k b }

/-- M 378-379 `Installable(m)` (Go: `Installable`). -/
def installable (m : Fact) : Bool :=
  m.type == go!"append" && m.prevLogIndex == 0 && decide (m.entries.length ≥ 1) &&
    decide (m.commit ≥ m.entries.length)

/-- M 382 `Machine(i, n) == snap[i] \o SubSeq(log[i], Len(snap[i]) + 1, n)` (Go:
`State.Machine`). -/
def State.machine (s : State) (k : Nat) (n : Int) : EvalM (List Entry) := do
  pure (concat (s.snap[k]!) (← subSeq (s.log[k]!) ((s.snap[k]!).length + 1) n))

/-- M 397-407 `InstallSnapshot(j, m)`, `j` at position `k` (Go: `State.InstallSnapshot`). -/
def State.installSnapshot (s : State) (k : Nat) (m : Fact) : EvalM (Option State) := do
  if !s.cfg.snapshots then return none
  if !(factsHas s.msgs m && installable m && m.dst == s.name k) then return none
  if m.term != s.currentTerm[k]! then return none
  if !(decide (m.entries.length > (s.snap[k]!).length)) then return none
  if !(decide ((m.entries.length : Int) > s.lastApplied[k]!)) then return none
  if !(← s.hasFirst k m m.entries.length) then return none
  return some { s with
    snap := setLog s.snap k m.entries, lastApplied := setInt s.lastApplied k m.entries.length }

/-- M 421-426 `Restart(i)` (Go: `State.Restart`). -/
def State.restart (s : State) (k : Nat) : State :=
  { s with
    role := setStr s.role k follower, commitIndex := setInt s.commitIndex k 0,
    lastApplied := setInt s.lastApplied k (s.snap[k]!).length,
    transfer := setBool s.transfer k false }

/-- M 461-462 `ElectionSafety` (Go: `State.ElectionSafety`). -/
def State.electionSafety (s : State) : Bool :=
  s.leaders.all (fun a => s.leaders.all (fun b => !(a.term == b.term && a.server != b.server)))

/-- M 465-466 `OneVotePerTerm` (Go: `State.OneVotePerTerm`). -/
def State.oneVotePerTerm (s : State) : Bool :=
  s.votes.all (fun a => s.votes.all (fun b => !(a.voter == b.voter && a.term == b.term && a.cand != b.cand)))

end HraftCheck
end EtcdGrove
end Perennial
