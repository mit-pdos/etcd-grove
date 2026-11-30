/-
Lean-first (no Rocq counterpart).

# Antithesis's TLA+ model of hashicorp raft in Lean: the binding (#68 H1, 2026-11-29)

The operators and actions of `RaftBinding.tla` (B; Go: `binding.go`), definition by definition. An
action is `EvalM (Option State)`: `some` its successor, `none` where the TLA+ action is false (the
Go's `(nil, false)`), an error where TLC stops with an evaluation error or where the Go panics with
a `NondetError` (two different successors). See `Types.lean` for the conventions; as there, a
conjunction's later conjuncts are evaluated (`andM`, `orM`, nested `do` blocks) only where the Go
evaluates them, so that each definition errs exactly where its Go twin panics. A Go loop is a fold
or a recursion over the same elements in the same order; an early `return` is a nested `if`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Raft

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-! ## Loops (binding-only helpers) -/

/-- `~a`. -/
def notM (a : EvalM Bool) : EvalM Bool := do pure !(← a)

/-- `\E x \in xs : f(x)`, evaluated in order, stopping at the first `x` that holds (Go: a loop
that returns or breaks at the first hit). -/
def anyM {α : Type} : List α → (α → EvalM Bool) → EvalM Bool
  | [], _ => pure false
  | x :: xs, f => do if (← f x) then pure true else anyM xs f

/-- `\A x \in xs : f(x)`, evaluated in order, stopping at the first `x` that fails. -/
def allM {α : Type} : List α → (α → EvalM Bool) → EvalM Bool
  | [], _ => pure true
  | x :: xs, f => do if (← f x) then allM xs f else pure false

/-- The first `x` of `xs` satisfying `f`, evaluated in order (Go: a loop returning at the first
hit). -/
def firstM {α : Type} : List α → (α → EvalM Bool) → EvalM (Option α)
  | [], _ => pure none
  | x :: xs, f => do if (← f x) then pure (some x) else firstM xs f

/-- The elements of `xs` satisfying `f`, in order, every element visited (Go: a loop appending). -/
def filterM {α : Type} (xs : List α) (f : α → EvalM Bool) : EvalM (List α) :=
  xs.foldlM (fun out x => do if (← f x) then pure (out ++ [x]) else pure out) []

/-- `a..b`, in order (Go: `for q := a; q <= b; q++`). -/
def intRange (a b : Int) : List Int := (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + i)

/-! ## Facts as the model writes them, from reported fields (B 30-66) -/

/-- B 32-34 (Go: `VoteFact`). -/
def voteFact (src : Str) (r : Req) : EvalM Fact := do
  let t ← r.term_
  let lli ← r.lastLogIndex_
  let llt ← r.lastLogTerm_
  pure { type := go!"vote", src, term := t, lastLogIndex := lli, lastLogTerm := llt }

/-- B 36-39 (Go: `AppendFact`); `r` a reported request or a `snapReq`. -/
def appendFact (src dst : Str) (r : Req) : EvalM Fact := do
  let t ← r.term_
  let p ← r.prevLogIndex_
  let pt ← r.prevLogTerm_
  let es ← r.entries_
  let c ← r.commit_
  pure { type := go!"append", src, dst, term := t, prevLogIndex := p, prevLogTerm := pt,
         entries := es, commit := c }

/-- B 41-43 (Go: `PreVoteFact`). -/
def preVoteFact (src : Str) (r : Req) : EvalM Fact := do
  let t ← r.term_
  let lli ← r.lastLogIndex_
  let llt ← r.lastLogTerm_
  pure { type := go!"prevote", src, term := t, lastLogIndex := lli, lastLogTerm := llt }

/-- B 45 (Go: `PreGrantFact`). -/
def preGrantFact (src dst : Str) (r : Req) : EvalM Fact := do
  let t ← r.term_
  pure { type := go!"pregrant", src, dst, term := t }

/-- B 47 (Go: `TimeoutNowFact`). -/
def timeoutNowFact (src dst : Str) : Fact := { type := go!"timeoutnow", src, dst }

/-- B 50-54 (Go: `State.SnapReq`): the InstallSnapshot request `q` as the installable append
request, a record with the fields of a reported append request. -/
def State.snapReq (s : State) (q : Req) : EvalM Req := do
  let t ← q.term_
  let es ←
    if (← andM (do pure (s.ledLog.has (← q.term_)))
          (do let i ← q.index_; pure (decide (i ≤ ((← s.ledLog.get (← q.term_)).length : Int))))) then
      do subSeq (← s.ledLog.get (← q.term_)) 1 (← q.index_)
    else pure []
  let c ← q.index_
  pure { has := qTerm ||| qPrevLogIndex ||| qPrevLogTerm ||| qEntries ||| qCommit, term := t,
         prevLogIndex := 0, prevLogTerm := 0, entries := es, commit := c }

/-- B 60-62 (Go: `State.SnapFacts`): the requests to install the snapshot `q` that `src` has sent
to `n`. -/
def State.snapFacts (s : State) (n src : Str) (q : Req) : EvalM (List Fact) :=
  filterM s.msgs (fun m =>
    andM (pure (installable m && m.src == src && m.dst == n)) <|
    andM (do pure (m.term == (← q.term_))) <|
    andM (do pure ((m.entries.length : Int) == (← q.index_)))
      (do pure (m.commit == (← q.index_))))

/-- B 64-66 (Go: `AckFact`). -/
def ackFact (src dst : Str) (r : Req) : EvalM Fact := do
  let t ← r.term_
  let p ← r.prevLogIndex_
  let es ← r.entries_
  pure { type := go!"ack", src, dst, term := t, index := p + es.length }

/-! ## Announced writes (B 68-144) -/

/-- B 72-75 (Go: `State.Pre`): the pre-image of node `k`'s next write, its facts empty. -/
def State.pre (s : State) (k : Nat) : Undo :=
  { term := s.currentTerm[k]!, voteTerm := s.voteTerm[k]!, voteFor := s.voteFor[k]!,
    keep := (s.log[k]!).length, suffix := [], confirmed := s.confirmed[k]!, snap := s.snap[k]!,
    base := s.base[k]! }

/-- B 77-79 (Go: `State.Remember`): `ns` with `undo[k] = pre` and the facts the step added. -/
def State.remember (s : State) (ns : State) (k : Nat) (pre : Undo) : State :=
  let u := { pre with msgs := factsMinus ns.msgs s.msgs, votes := votesMinus ns.votes s.votes }
  { ns with undo := setUndo s.undo k (some u) }

/-- B 84 (Go: `BootSnapIndex`). -/
def bootSnapIndex (ev : Event) : EvalM Int :=
  if ev.has_ fSnapIndex then ev.snapIndex_ else pure 0

/-- B 85 (Go: `BootSnapTerm`). -/
def bootSnapTerm (ev : Event) : EvalM Int :=
  if ev.has_ fSnapTerm then ev.snapTerm_ else pure 0

/-- B 86 (Go: `BootFirst`). -/
def bootFirst (ev : Event) : EvalM Int :=
  if ev.has_ fFirstIndex then ev.firstIndex_ else pure 1

/-- B 90 (Go: `EffLog`). -/
def effLog (l sn : List Entry) (b : Int) : List Entry :=
  if b ≥ l.length ∧ sn.length ≥ l.length then sn else l

/-- B 92 (Go: `State.JunkAt`). -/
def State.junkAt (s : State) (k : Nat) : Int :=
  if s.junk[k]! > 0 then s.junk[k]! else 0 - s.junk[k]!

/-- B 98-100, `Recovered`'s conjuncts before its LET (Go: `recoveredHead`). -/
def recoveredHead (ev : Event) (t vt : Int) (vf : Str) (sn : List Entry) : EvalM Bool := do
  if (← ev.term_) != t then return false
  if (← ev.voteTerm_) != vt then return false
  if (← ev.voteFor_) != vf then return false
  if (← bootSnapIndex ev) != sn.length then return false
  if (← andM (pure (decide (sn.length > 0)))
        (do pure ((← bootSnapTerm ev) != (← atE sn sn.length).term))) then return false
  return true

/-- B 101-107, `Recovered`'s LET (Go: `State.recoveredTail`); both disjuncts evaluated. -/
def State.recoveredTail (s : State) (k : Nat) (ev : Event) (l sn : List Entry) (b : Int) :
    EvalM Bool := do
  let (last0, last1) ←
    if (← ev.lastIndex_) ≥ (← bootSnapIndex ev) then do pure (← ev.lastIndex_, ← ev.lastTerm_)
    else do pure (← bootSnapIndex ev, ← bootSnapTerm ev)
  let le := effLog l sn b
  let first ← andM (pure (last0 == le.length && last1 == termAt le le.length))
    (orM (do pure (decide ((← ev.lastIndex_) ≤ (← bootSnapIndex ev))))
      (orM (do pure ((← bootFirst ev) == b + 1)) (pure (s.junk[k]! != 0))))
  let second ← andM (pure (s.junk[k]! != 0)) (do pure ((← ev.lastIndex_) == s.junkAt k))
  return first || second

/-- B 97-107 (Go: `State.Recovered`): the boot report matches durable state. -/
def State.recovered (s : State) (k : Nat) (ev : Event) (t vt : Int) (vf : Str) (l sn : List Entry)
    (b : Int) : EvalM Bool :=
  andM (recoveredHead ev t vt vf sn) (s.recoveredTail k ev l sn b)

/-- B 110-127 (Go: `State.RestartAs`). -/
def State.restartAs (s : State) (k : Nat) (u : Undo) (l : List Entry) : State :=
  let ns := { s with
    currentTerm := setInt s.currentTerm k u.term, voteTerm := setInt s.voteTerm k u.voteTerm,
    voteFor := setStr s.voteFor k u.voteFor, log := setLog s.log k (effLog l u.snap u.base),
    snap := setLog s.snap k u.snap, base := setInt s.base k u.base,
    confirmed := setConfirmed s.confirmed k u.confirmed, role := setStr s.role k follower,
    commitIndex := setInt s.commitIndex k 0, lastApplied := setInt s.lastApplied k u.snap.length,
    transfer := setBool s.transfer k false, msgs := factsMinus s.msgs u.msgs,
    votes := votesMinus s.votes u.votes }
  -- An undone leader append was never sent.
  if s.role[k]! == leader && s.ledLog.has (s.currentTerm[k]!) then
    { ns with ledLog := s.ledLog.with (s.currentTerm[k]!) l }
  else ns

/-- B 129-144 (Go: `State.Boot`). -/
def State.boot (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then
    -- Not bootstrapped yet, or killed during bootstrap.
    let ready := if (← ev.lastIndex_) ≥ 1 then setAdd s.ready n else s.ready
    if (← ev.lastIndex_) ≥ 1 then
      let k ← s.idx n
      if !(← s.recovered k ev (s.currentTerm[k]!) (s.voteTerm[k]!) (s.voteFor[k]!) (s.log[k]!)
            (s.snap[k]!) (s.base[k]!)) then
        return none
    return some { s with ready }
  let k ← s.idx n
  let undo := setUndo s.undo k none
  let cur ← s.recovered k ev (s.currentTerm[k]!) (s.voteTerm[k]!) (s.voteFor[k]!) (s.log[k]!)
    (s.snap[k]!) (s.base[k]!)
  let mut out : Option State := none
  if cur then out := some { s.restart k with undo }
  -- The second disjunct, explored by TLC as well.
  match s.undo[k]! with
  | some u =>
    if !cur then
      if (← recoveredHead ev u.term u.voteTerm u.voteFor u.snap) then
        let l := concat (← subSeq (s.log[k]!) 1 u.keep) u.suffix
        if (← s.recoveredTail k ev l u.snap u.base) then
          out := some { s.restartAs k u l with undo }
  | none => pure ()
  return out

/-! ## Writes (B 147-205) -/

/-- M 197-201 `SetVoteFor(i, c)` for `c` the reported value, read lazily (Go:
`State.setVoteForValue`). -/
def State.setVoteForValue (s : State) (k : Nat) (v : Scalar) : EvalM (Option State) := do
  if !v.isStr then
    if s.voteTerm[k]! == s.currentTerm[k]! then return none
    if s.msgs.any (fun m => m.type == go!"vote") then
      evalError "a number compared with a server (LastVoteCand's value)"
    return none
  return s.setVoteFor k v.str

/-- B 149-161 (Go: `State.StableSet`). -/
def State.stableSet (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return some s
  let k ← s.idx n
  let key ← ev.key_
  let r ←
    if key == go!"CurrentTerm" then do
      if (← (← ev.value_).int_) == s.currentTerm[k]! then pure (some s)
      else if (← andM (pure (s.role[k]! == candidate))
                (do pure ((← (← ev.value_).int_) == s.currentTerm[k]! + 1))) then
        pure (s.startElection k)
      else pure (s.adoptTerm k (← (← ev.value_).int_))
    else if key == go!"LastVoteTerm" then do
      if (← (← ev.value_).int_) == s.currentTerm[k]! then pure (s.setVoteTerm k) else pure none
    else if key == go!"LastVoteCand" then do
      s.setVoteForValue k (← ev.value_)
    else pure none
  match r with
  | none => return none
  | some ns => return some (s.remember ns k (s.pre k))

/-- `Storing`'s and `Deleting`'s witnesses (B 164-168, 183-186) as TLC enumerates them (Go: the
loops of `LogStore` and `LogDelete`): every request `m` of `msgs` passing `ok` gives a successor
`step m` (`none`: not a witness); an error in any is an error, and two that differ in `log[k]` or
`confirmed[k]` are a `NondetError`; the first witness's successor. -/
def State.witnesses (s : State) (k : Nat) (what : String) (ok : Fact → EvalM Bool)
    (step : Fact → EvalM (Option State)) : EvalM (Option State) :=
  s.msgs.foldlM (fun (ns : Option State) m => do
    if !(← ok m) then return ns
    match ← step m with
    | none => return ns
    | some w =>
      match ns with
      | some ns =>
        if !(entriesEqual (ns.log[k]!) (w.log[k]!) && ns.confirmed[k]! == w.confirmed[k]!) then
          nondet what
        return some ns
      | none => return some w) none

/-- B 170-181 (Go: `State.LogStore`), with `Storing` (B 164-168) evaluated as TLC enumerates it. -/
def State.logStore (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then
    -- Bootstrap stores the configuration entry the model starts with.
    if (← ev.first_) != 1 then return none
    let es ← ev.entries_
    if !entriesEqual es (s.log[← s.idx n]!) then return none
    return some { s with ready := setAdd s.ready n }
  let k ← s.idx n
  if (← ev.first_) != (s.log[k]!).length + 1 then return none
  let ns ←
    if s.role[k]! == leader then do
      pure (s.leaderAppend k (← ev.entries_))
    else do
      let first ← ev.first_
      s.witnesses k "log.store: two requests store different logs"
        (fun m => do
          if !(m.type == go!"append" && m.dst == n && m.term == s.currentTerm[k]! &&
              decide (first > m.prevLogIndex) &&
              decide (first - m.prevLogIndex ≤ m.entries.length)) then return false
          return entriesEqual (← subSeq m.entries (first - m.prevLogIndex) m.entries.length)
            (← ev.entries_))
        (fun m => s.storeEntries k m (first - m.prevLogIndex))
  match ns with
  | none => return none
  | some ns => return some (s.remember ns k (s.pre k))

/-- B 191-205 (Go: `State.LogDelete`), its four disjuncts all explored (two holding are a
`NondetError`), `Deleting` (B 183-186) as `Storing` in `logStore`. -/
def State.logDelete (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return none
  let k ← s.idx n
  let mut out : Option State := none
  let mut count : Nat := 0
  -- The old log a snapshot replaced (R4): no step.
  if (← andM (pure (decide (s.junk[k]! > 0))) (do pure ((← ev.to_) == s.junk[k]!))) then
    out := some s
    count := count + 1
  -- A range already compacted: no step.
  if (← andM (pure (decide (s.junk[k]! ≤ 0))) (do pure (decide ((← ev.to_) ≤ s.base[k]!)))) then
    out := some s
    count := count + 1
  -- CompactLog.
  if (← andM (pure (decide (s.junk[k]! ≤ 0))) (do pure (decide ((← ev.from_) ≤ s.base[k]! + 1)))) then
    if let some w := s.compactLog k (← ev.to_) then
      out := some (s.remember w k (s.pre k))
      count := count + 1
  -- DeleteSuffix from the first conflict.
  if (← andM (pure (decide (s.junk[k]! ≤ 0))) <|
        andM (do pure (decide ((← ev.from_) > s.base[k]!)))
          (do pure ((← ev.to_) == (s.log[k]!).length))) then
    let from_ ← ev.from_
    let ds ← s.witnesses k "log.delete: two requests delete differently"
      (fun m => pure (m.type == go!"append" && m.dst == n && m.term == s.currentTerm[k]! &&
          decide (from_ > m.prevLogIndex) && decide (from_ - m.prevLogIndex ≤ m.entries.length)))
      (fun m => s.deleteSuffix k m (from_ - m.prevLogIndex))
    if let some ds := ds then
      let pre := { s.pre k with keep := from_ - 1,
                                suffix := ← subSeq (s.log[k]!) from_ (s.log[k]!).length }
      out := some (s.remember ds k pre)
      count := count + 1
  if count > 1 then nondet "log.delete: two of its disjuncts hold"
  return out

/-! ## Roles (B 208-217) -/

/-- B 211-217 (Go: `State.Role_`). -/
def State.role_ (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return some s
  let k ← s.idx n
  let r ← ev.role_
  if r == go!"follower" then return some (s.becomeFollower k)
  if r == go!"candidate" then
    if s.tn.has n then return s.timeoutNow k
    return some (s.becomeCandidate k)
  if r == go!"leader" then return s.becomeLeader k
  return some s

/-! ## Requests sent (B 220-334) -/

/-- B 225-228 (Go: `State.LedCommit`). -/
def State.ledCommit (s : State) (k : Nat) (c : Int) : EvalM Bool := do
  if !(c ≤ (s.log[k]!).length) then return false
  let t := (← atE (s.log[k]!) c).term
  if !leadersHas s.leaders { server := s.name k, term := t } then return false
  return s.isQuorum (s.acked k (← atE (s.log[k]!) c).term c)

/-- B 232-235 (Go: `State.RecordedIn`). -/
def State.recordedIn (s : State) (l : List Entry) (c t : Int) : EvalM Bool := do
  if !(c ≤ l.length ∧ c ≤ s.chain.length) then return false
  if !s.termLen.any (fun p => decide (p.1 ≤ t) && decide (p.2 ≥ c)) then return false
  return entriesEqual (← subSeq s.chain 1 c) (← subSeq l 1 c)

/-- B 238 (Go: `State.SendCommits`). -/
def State.sendCommits (s : State) (l : List Entry) (c t : Int) : EvalM Bool :=
  andM (pure (decide (c > 0))) (notM (s.recordedIn l c t))

/-- B 265-280 (Go: `State.FromLed`), also the guards of `SendAppendWithCommit` (B 243-254): `n`
the sender, `ev.peer` the receiver, `r` the request. -/
def State.fromLed (s : State) (n : Str) (ev : Event) (r : Req) : EvalM Bool := do
  let t ← r.term_
  if !leadersHas s.leaders { server := n, term := t } then return false
  if !s.ledLog.has t then return false
  if (← ev.peer_) == n then return false
  let l ← s.ledLog.get t
  let p ← r.prevLogIndex_
  if !(p + (← r.entries_).length ≤ l.length) then return false
  if (← r.prevLogTerm_) != termAt l p then return false
  if !entriesEqual (← r.entries_) (← subSeq l (p + 1) (p + (← r.entries_).length)) then return false
  let c ← r.commit_
  if (← s.sendCommits l c t) then
    let k ← s.idx n
    if !(← s.ledCommit k c) then return false
    if !((← atE (s.log[k]!) c).term ≤ t) then return false
    if !(← andM (pure (decide (c ≤ l.length)))
          (do pure (entriesEqual (← subSeq (s.log[k]!) 1 c) (← subSeq l 1 c)))) then return false
  return true

/-- B 243-262 (Go: `State.SendAppendWithCommit`): `SendAppend`, preceded by an unseen
`LeaderCommit` if `c` is not yet covered; its guards are `fromLed`'s. -/
def State.sendAppendWithCommit (s : State) (n j : Str) (r : Req) : EvalM State := do
  let t ← r.term_
  let c ← r.commit_
  let l ← s.ledLog.get t
  let mut ns := s
  if (← s.sendCommits l c t) then
    let k ← s.idx n
    ns := { ns with commitIndex := setInt s.commitIndex k (imax (s.commitIndex[k]!) c) }
  return { ns with msgs := factsAdd s.msgs (← appendFact n j r) }

/-- B 304 (Go: `State.Over`). -/
def State.over (s : State) (t : Int) : Bool := s.currentTerm.all (fun ct => decide (ct > t))

/-- B 306-334 (Go: `State.Send`). -/
def State.send (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return none
  let k ← s.idx n
  let kind ← ev.kind_
  if kind == go!"vote" then
    -- Both disjuncts explored.
    let a := factsHas s.msgs (← voteFact n (← ev.req_))
    let b := s.over (← (← ev.req_).term_)
    if !(a || b) then return none
    return some s
  if kind == go!"prevote" then
    if !s.cfg.preVote then return none
    let m ← preVoteFact n (← ev.req_)
    if !factsHas s.msgs m && s.role[k]! == candidate &&
        m.equal (s.preVoteRequest k (s.currentTerm[k]! + 1)) then
      return s.sendPreVote k
    return some s
  if kind == go!"timeoutnow" then
    if factsHas s.msgs (timeoutNowFact n (← ev.peer_)) then return some s
    return s.sendTimeoutNow k (← ev.peer_)
  if kind == go!"heartbeat" || kind == go!"append" then
    if s.over (← (← ev.req_).term_) then return some s
    if !(← s.fromLed n ev (← ev.req_)) then return none
    return some (← s.sendAppendWithCommit n (← ev.peer_) (← ev.req_))
  if kind == go!"snapshot" then
    if s.over (← (← ev.req_).term_) then return some s
    let r ← s.snapReq (← ev.req_)
    if r.entries.length != (← (← ev.req_).index_) then return none
    if !((← (← ev.req_).index_) ≥ 1) then return none
    if (← atE r.entries (← (← ev.req_).index_)).term != (← (← ev.req_).lastTerm_) then return none
    if !(← s.fromLed n ev r) then return none
    return some (← s.sendAppendWithCommit n (← ev.peer_) r)
  return none

/-! ## rpc.reply (B 337-413) -/

/-- B 340-342 (Go: `State.LateCommit`). -/
def State.lateCommit (s : State) (ns : State) (k : Nat) (c : Int) : EvalM (Option State) := do
  if !(← s.ledCommit k c) then return none
  return some { ns with commitIndex := setInt s.commitIndex k c }

/-- B 347 `moved == ev.commit > commitIndex[n]` (Go: `State.moved`). -/
def State.moved (s : State) (k : Nat) (ev : Event) : EvalM Bool := do
  pure (decide ((← ev.commit_) > s.commitIndex[k]!))

/-- B 353 `IF moved THEN LateCommit(n, ev.commit) ELSE UNCHANGED commitIndex` (Go:
`State.commitMove`). -/
def State.commitMove (s : State) (ns : State) (k : Nat) (ev : Event) : EvalM (Option State) := do
  if (← s.moved k ev) then s.lateCommit ns k (← ev.commit_) else pure (some ns)

/-- M 310 `Confirm` for node `k`, as B uses it (Go: `State.confirmAck`). -/
def State.confirmAck (s : State) (k : Nat) (t last : Int) : List Confirmed :=
  let idx := if (s.confirmed[k]!).term == t then imax (s.confirmed[k]!).index last else last
  setConfirmed s.confirmed k { term := t, index := idx }

/-- B 344-413 (Go: `State.Reply`). -/
def State.reply (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return some s
  let k ← s.idx n
  let kind ← ev.kind_
  if kind == go!"vote" then
    if (← (← ev.resp_).granted_) then
      if !votesHas s.votes { voter := n, term := ← (← ev.req_).term_, cand := ← ev.src_ } then
        return none
      let g : Fact := { type := go!"grant", src := n, dst := ← ev.src_, term := ← (← ev.req_).term_ }
      let ns := { s with msgs := factsAdd s.msgs g }
      return (← s.commitMove ns k ev)
    if !((← (← ev.resp_).term_) ≤ s.currentTerm[k]!) then return none
    return (← s.commitMove s k ev)
  if kind == go!"prevote" then
    -- GrantPreVote, checked against the reported request; a fact only if the request is one.
    let mut ns := s
    if (← (← ev.resp_).granted_) then
      if !((← ev.src_) != n) then return none
      let m ← preVoteFact (← ev.src_) (← ev.req_)
      if !(m.term ≥ s.currentTerm[k]!) then return none
      if !s.upToDate m k then return none
      if factsHas s.msgs m then
        ns := { ns with msgs := factsAdd s.msgs (← preGrantFact n (← ev.src_) (← ev.req_)) }
    return (← s.commitMove ns k ev)
  if kind == go!"timeoutnow" then
    -- Already a candidate, so no role event was reported.
    if s.tn.has n then return s.timeoutNow k
    return some s
  if kind == go!"append" then
    if (← (← ev.resp_).success_) then
      -- Ack, then FollowerCommit or LateCommit.
      let m ← appendFact (← ev.src_) n (← ev.req_)
      let last := m.prevLogIndex + m.entries.length
      if !factsHas s.msgs m then return none
      if s.currentTerm[k]! != m.term then return none
      if !(← s.prevOk k m) then return none
      if !(← s.hasFirst k m m.entries.length) then return none
      let ns := { s with msgs := factsAdd s.msgs (← ackFact n (← ev.src_) (← ev.req_)),
                         confirmed := s.confirmAck k m.term last }
      if !(← s.moved k ev) then return some ns
      if (← ev.commit_) ≤ m.commit then
        return some { ns with commitIndex := setInt s.commitIndex k (← ev.commit_) }
      return (← s.lateCommit ns k (← ev.commit_))
    if !((← (← ev.resp_).term_) ≤ s.currentTerm[k]!) then return none
    return (← s.commitMove s k ev)
  if kind == go!"snapshot" then
    if (← (← ev.resp_).success_) then
      -- Ack: the node holds the snapshot's entries (R4).
      match s.pending[k]! with
      | none => return none
      | some m =>
        let last : Int := m.entries.length
        if !installable m then return none
        if last != (← (← ev.req_).index_) then return none
        if !factsHas s.msgs m then return none
        if s.currentTerm[k]! != m.term then return none
        if !(← s.hasFirst k m last) then return none
        let ns := { s with
          msgs := factsAdd s.msgs { type := go!"ack", src := n, dst := m.src, term := m.term, index := last },
          confirmed := s.confirmAck k m.term last }
        if !(← s.moved k ev) then return some ns
        if (← ev.commit_) ≤ m.commit then
          return some { ns with commitIndex := setInt s.commitIndex k (← ev.commit_) }
        return (← s.lateCommit ns k (← ev.commit_))
    if !((← (← ev.resp_).term_) ≤ s.currentTerm[k]!) then return none
    return (← s.commitMove s k ev)
  return none

/-- B 416-437 (Go: `State.Return`): a successful reply must be one the model saw sent; both
disjuncts of each arm explored. -/
def State.return_ (s : State) (ev : Event) : EvalM (Option State) := do
  let kind ← ev.kind_
  if kind == go!"vote" then
    if (← (← ev.resp_).granted_) then
      let a := factsHas s.msgs
        { type := go!"grant", src := ← ev.peer_, dst := ← ev.node_, term := ← (← ev.req_).term_ }
      -- forgotten: n has left that term
      let b := decide (s.currentTerm[← s.idx (← ev.node_)]! > (← (← ev.req_).term_))
      if !(a || b) then return none
    return some s
  if kind == go!"append" || kind == go!"heartbeat" then
    if (← (← ev.resp_).success_) then
      let n ← ev.node_
      let a ← s.msgs.foldlM (fun (a : Bool) m => do
        if (← andM (pure (m.type == go!"ack")) <| andM (do pure (m.src == (← ev.peer_))) <|
              andM (pure (m.dst == n)) <| andM (do pure (m.term == (← (← ev.req_).term_)))
              (do pure (decide (m.index ≥ (← (← ev.req_).prevLogIndex_) +
                (← (← ev.req_).entries_).length)))) then
          return true
        return a) false
      -- forgotten: n has left that term and its commit covers it
      let k ← s.idx n
      let b ← andM (do pure (decide (s.currentTerm[k]! > (← (← ev.req_).term_))))
        (do pure (decide (s.commitIndex[k]! ≥ (← (← ev.req_).prevLogIndex_) +
          (← (← ev.req_).entries_).length)))
      if !(a || b) then return none
    return some s
  if kind == go!"snapshot" then
    if (← (← ev.resp_).success_) then
      let n ← ev.node_
      let a ← s.msgs.foldlM (fun (a : Bool) m => do
        if (← andM (pure (m.type == go!"ack")) <| andM (do pure (m.src == (← ev.peer_))) <|
              andM (pure (m.dst == n)) <| andM (do pure (m.term == (← (← ev.req_).term_)))
              (do pure (decide (m.index ≥ (← (← ev.req_).index_))))) then
          return true
        return a) false
      let b := decide (s.currentTerm[← s.idx n]! > (← (← ev.req_).term_))
      if !(a || b) then return none
    return some s
  -- A pre-grant may answer a request that was never a fact.
  if kind == go!"prevote" || kind == go!"timeoutnow" then return some s
  return none

/-! ## fsm.apply (B 440-491) -/

/-- B 444 (Go: `State.ApplyFollows`). -/
def State.applyFollows (s : State) (k : Nat) (c : Int) : EvalM Bool :=
  andM (pure (decide (c > s.commitIndex[k]!))) (notM (s.ledCommit k c))

/-- B 448 (Go: `State.Skipped`): a command among the entries `lastApplied[k]+1 .. n-1`. -/
def State.skipped (s : State) (k : Nat) (n : Int) : EvalM Bool :=
  anyM (intRange (s.lastApplied[k]! + 1) (n - 1)) (fun q => do
    pure ((← atE (s.log[k]!) q).type == go!"command"))

/-- B 452-468 (Go: `State.SeeCommit`): `ns` with `commitIndex`, `confirmed` and `msgs` as the step
sets them, or `none`. -/
def State.seeCommit (s : State) (ns : State) (k : Nat) (c : Int) : EvalM (Option State) := do
  if c ≤ s.commitIndex[k]! then return some ns
  if (← s.ledCommit k c) then return some { ns with commitIndex := setInt s.commitIndex k c }
  match s.pending[k]! with
  | none => return none
  | some m =>
    let last := m.prevLogIndex + m.entries.length
    if !factsHas s.msgs m then return none
    if s.currentTerm[k]! != m.term then return none
    if !(← s.prevOk k m) then return none
    if !(← s.hasFirst k m m.entries.length) then return none
    let out := { ns with
      msgs := factsAdd s.msgs { type := go!"ack", src := s.name k, dst := m.src, term := m.term, index := last },
      confirmed := s.confirmAck k m.term last }
    if !(c ≤ m.commit) then return none
    return some { out with commitIndex := setInt s.commitIndex k c }

/-- B 472-476 (Go: `State.LateApply`). -/
def State.lateApply (s : State) (k : Nat) (ev : Event) : EvalM Bool := do
  match s.pending[k]! with
  | none => return false
  | some p =>
    if !installable p then return false
    if !((← ev.index_) ≤ (s.snap[k]!).length) then return false
    if !((← ev.index_) ≤ s.lastApplied[k]!) then return false
    return (← atE (s.snap[k]!) (← ev.index_)) == (← ev.entry_)

/-- B 478-491 (Go: `State.FsmApply`). -/
def State.fsmApply (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if (← andM (pure (s.ready.has n)) (do s.lateApply (← s.idx n) ev)) then return some s
  if !s.ready.has n then return none
  let k ← s.idx n
  let q ← ev.index_
  if !(q > s.lastApplied[k]! ∧ q ≤ (s.log[k]!).length) then return none
  if (← ev.entry_).type != go!"command" then return none
  if (← atE (s.log[k]!) q) != (← ev.entry_) then return none
  if (← s.skipped k q) then return none
  match ← s.seeCommit s k (← ev.commit_) with
  | none => return none
  | some ns =>
    -- Apply, k - lastApplied[n] times.
    if !(q ≤ ns.commitIndex[k]!) then return none
    return some { ns with lastApplied := setInt s.lastApplied k q }

/-! ## Snapshots (B 494-552) -/

/-- B 497-501 (Go: `State.Installing`). -/
def State.installing (s : State) (k : Nat) (ev : Event) : EvalM Bool := do
  match s.pending[k]! with
  | none => return false
  | some m =>
    if !installable m then return false
    if m.entries.length != (← ev.index_) then return false
    return (← atE m.entries (← ev.index_)).term == (← ev.term_)

/-- B 506-509 (Go: `State.Replaces`). -/
def State.replaces (s : State) (n : Str) (ev : Event) : EvalM Bool := do
  if !(← andM (do pure ((← ev.e_) == go!"snap.store")) <|
        andM (do pure ((← ev.kind_) == go!"install")) (pure (s.ready.has n))) then return false
  let k ← s.idx n
  if !(← s.installing k ev) then return false
  match s.pending[k]! with
  | none => evalError "nil dereference (pending, Replaces)" -- unreachable: installing holds
  | some m => notM (s.hasFirst k m (← ev.index_))

/-- B 512-515 (Go: `State.FirstDiff`): the least `q` in `1..Len(m.entries)+1` satisfying its
predicate (`CHOOSE` over an interval enumerates it in order); an error if there is none. -/
def State.firstDiff (s : State) (k : Nat) (m : Fact) : EvalM Int := do
  let l := s.log[k]!
  let r ← firstM (intRange 1 (m.entries.length + 1)) (fun q => do
    let p1 ← orM (pure (q == m.entries.length + 1)) <| orM (pure (decide (q > l.length)))
      (do pure ((← atE l q).term != (← atE m.entries q).term))
    if !p1 then return false
    allM (intRange 1 (q - 1)) (fun x =>
      andM (pure (decide (x ≤ l.length)))
        (do pure ((← atE l x).term == (← atE m.entries x).term))))
  match r with
  | some q => return q
  | none => evalError "CHOOSE with no element satisfying it (FirstDiff)"

/-- B 517-552 (Go: `State.SnapStore`). -/
def State.snapStore (s : State) (n : Str) (ev : Event) : EvalM (Option State) := do
  if !s.ready.has n then return none
  let k ← s.idx n
  if (← ev.kind_) == go!"install" then
    if !(← s.installing k ev) then return none
    match s.pending[k]! with
    | none => evalError "nil dereference (pending, SnapStore)" -- unreachable: installing holds
    | some m =>
      let ns ←
        if (← s.replaces n ev) then do
          if !factsHas s.msgs m || m.term != s.currentTerm[k]! then return none
          if !((← ev.index_) > (s.snap[k]!).length ∧ (← ev.index_) > s.lastApplied[k]!) then
            return none
          if !((← s.firstDiff k m) > (s.snap[k]!).length) then return none
          pure { s with
            log := setLog s.log k m.entries, base := setInt s.base k (← ev.index_),
            snap := setLog s.snap k m.entries, lastApplied := setInt s.lastApplied k (← ev.index_),
            confirmed := setConfirmed s.confirmed k { term := m.term, index := ← ev.index_ } }
        else do
          match ← s.installSnapshot k m with
          | none => return none
          | some ns => pure ns
      let pre := { s.pre k with keep := 0, suffix := s.log[k]! }
      return some (s.remember ns k pre)
  -- takeSnapshot: Apply up to its index, after SeeCommit, then TakeSnapshot.
  let q ← ev.index_
  -- Repeat snapshot at the same FSM state, or one finished after a newer install: no step.
  if q ≤ (s.snap[k]!).length then return some s
  if !(← andM (pure (decide (q ≤ (s.log[k]!).length)))
        (do pure ((← atE (s.log[k]!) q).term == (← ev.term_)))) then return none
  if (← s.skipped k (q + 1)) then return none
  match ← s.seeCommit s k (← ev.commit_) with
  | none => return none
  | some ns =>
    if !(q ≤ ns.commitIndex[k]!) then return none
    let ns := { ns with lastApplied := setInt s.lastApplied k (imax (s.lastApplied[k]!) q),
                        snap := setLog s.snap k (← s.machine k q) }
    return some (s.remember ns k (s.pre k))

/-- B 554-566 (Go: `State.Bind`). -/
def State.bind (s : State) (ev : Event) : EvalM (Option State) := do
  let e ← ev.e_
  if e == go!"boot" then return (← s.boot (← ev.node_) ev)
  if e == go!"stable.set" then return (← s.stableSet (← ev.node_) ev)
  if e == go!"log.store" then return (← s.logStore (← ev.node_) ev)
  if e == go!"log.delete" then return (← s.logDelete (← ev.node_) ev)
  if e == go!"role" then return (← s.role_ (← ev.node_) ev)
  if e == go!"rpc.send" then return (← s.send (← ev.node_) ev)
  if e == go!"rpc.reply" then return (← s.reply (← ev.node_) ev)
  if e == go!"rpc.return" then return (← s.return_ ev)
  if e == go!"fsm.apply" then return (← s.fsmApply (← ev.node_) ev)
  if e == go!"snap.store" then return (← s.snapStore (← ev.node_) ev)
  if e == go!"rpc.fail" || e == go!"rpc.recv" then return some s
  -- Includes Gap: the stream has a hole.
  return none

/-! ## Forgetting facts (B 569-629) -/

/-- B 583-588 `done'` (Go: `Replied`'s first `if` chain, `out.Done`), `e` the report's event:
`ns.done` where no branch writes it. `s.pos` is `-1` off `Server`, where the Go writes nothing. -/
def State.repliedDone (s ns : State) (e : Str) (ev : Event) : EvalM (List (List DoneItem)) := do
  if (← andM (pure (e == go!"rpc.reply")) (do pure ((← ev.kind_) == go!"append"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      return setDone s.done k
        (bump (s.done[k.toNat]!) (← appendFact (← ev.src_) (← ev.node_) (← ev.req_)) (0 - 1))
    return ns.done
  else if (← andM (pure (e == go!"rpc.reply")) <| andM (do pure ((← ev.kind_) == go!"snapshot"))
      (do pure (s.pending[← s.idx (← ev.node_)]!).isSome)) then
    let k ← s.idx (← ev.node_)
    match s.pending[k]! with
    | some p => return setDone s.done k (bump (s.done[k]!) p (0 - 1))
    | none => return ns.done -- unreachable: tested above
  else if (← andM (pure (e == go!"rpc.send"))
      (orM (do pure ((← ev.kind_) == go!"append")) (do pure ((← ev.kind_) == go!"heartbeat")))) then
    let k := s.pos (← ev.peer_)
    if k ≥ 0 then
      return setDone s.done k
        (bump (s.done[k.toNat]!) (← appendFact (← ev.node_) (← ev.peer_) (← ev.req_)) 1)
    return ns.done
  else if (← andM (pure (e == go!"rpc.send")) <| andM (do pure ((← ev.kind_) == go!"snapshot"))
      (do pure !(s.over (← (← ev.req_).term_)))) then
    let k := s.pos (← ev.peer_)
    if k ≥ 0 then
      return setDone s.done k (bump (s.done[k.toNat]!)
        (← appendFact (← ev.node_) (← ev.peer_) (← s.snapReq (← ev.req_))) 1)
    return ns.done
  else return ns.done

/-- B 589-596 `pending'` (Go: `Replied`'s second `if` chain, `out.Pending`): `ns.pending` where no
branch writes it. Off `Server` (`pos` is `-1`) the Go's setters, and the EXCEPT, leave `s`'s. -/
def State.repliedPending (s ns : State) (e : Str) (ev : Event) : EvalM (List (Option Fact)) := do
  if (← andM (pure (e == go!"rpc.recv")) (do pure ((← ev.kind_) == go!"append"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      let m ← appendFact (← ev.src_) (← ev.node_) (← ev.req_)
      return setPending s.pending k (some m)
    return ns.pending
  else if (← andM (pure (e == go!"rpc.recv")) (do pure ((← ev.kind_) == go!"snapshot"))) then
    let k := s.pos (← ev.node_)
    if k ≥ 0 then
      -- CHOOSE m \in SnapFacts(..) : TRUE, the least in TLC's order.
      let fs ← s.snapFacts (← ev.node_) (← ev.src_) (← ev.req_)
      match fs with
      | [] => return setPending s.pending k none
      | f0 :: rest =>
        let best := rest.foldl (fun best f => if compareAppend f best < 0 then f else best) f0
        return setPending s.pending k (some best)
    return ns.pending
  else if (← andM (pure (e == go!"rpc.reply"))
      (orM (do pure ((← ev.kind_) == go!"append")) (do pure ((← ev.kind_) == go!"snapshot")))) then
    return setPending s.pending (s.pos (← ev.node_)) none
  else if e == go!"boot" then
    return setPending s.pending (s.pos (← ev.node_)) none
  else return ns.pending

/-- B 580-596 (Go: `State.Replied`): `ns` with `done'` (`repliedDone`) and `pending'`
(`repliedPending`), from `s`, the state before the step. -/
def State.replied (s : State) (ns : State) (ev : Event) : EvalM State := do
  let e ← ev.e_
  let done ← s.repliedDone ns e ev
  let pending ← s.repliedPending ns e ev
  return { ns with done, pending }

/-- B 599-617, `Garbage`'s predicate for fact `m` (Go: `State.isGarbage`). -/
def State.isGarbage (s : State) (m : Fact) : EvalM Bool := do
  if m.type == go!"append" then
    let k ← s.idx m.dst
    if (match s.pending[k]! with | some p => p.equal m | none => false) then return false
    return decide (s.currentTerm[k]! > m.term) || decide (count (s.done[k]!) m ≤ 0)
  if m.type == go!"vote" then return s.over m.term
  if m.type == go!"grant" then return decide (s.currentTerm[← s.idx m.dst]! > m.term)
  -- Useless once the candidate reached that term.
  if m.type == go!"prevote" then return decide (s.currentTerm[← s.idx m.src]! ≥ m.term)
  if m.type == go!"pregrant" then return decide (s.currentTerm[← s.idx m.dst]! ≥ m.term)
  -- No term; at most one per pair of nodes.
  if m.type == go!"timeoutnow" then return false
  if m.type == go!"ack" then
    -- Kept while a late leader commit (LedCommit) may need it.
    if s.commitIndex[← s.idx m.dst]! ≥ m.index then
      if s.leaders.all (fun l => !(l.server == m.dst && decide (l.term ≥ m.term) && !s.over l.term)) then
        return true
    return s.msgs.any (fun a => a.type == go!"ack" && a.src == m.src && a.dst == m.dst &&
      a.term == m.term && decide (a.index > m.index))
  evalError "a CASE with no arm true (Garbage)"

/-- B 598-617 (Go: `State.Garbage`). -/
def State.garbage (s : State) : EvalM (List Fact) := filterM s.msgs s.isGarbage

/-- B 620 (Go: `State.StaleLed`). -/
def State.staleLed (s : State) : List Int :=
  s.ledLog.filterMap (fun p => if s.over p.1 then some p.1 else none)

/-- B 27 (Go: `GCBatch`). -/
def gcBatch : Nat := 32

/-- `GC`'s guard (B 623; Go: `State.GCDue`); `Step` requires its negation (B 766). -/
def State.gcDue (s : State) : EvalM Bool :=
  orM (do pure (decide ((← s.garbage).length ≥ gcBatch))) (pure (s.staleLed.length != 0))

/-- Go: `intsHas`. -/
def intsHas (s : List Int) (x : Int) : Bool := s.any (fun y => y == x)

/-- B 622-629 (Go: `State.GC`), from a state where `gcDue` holds. -/
def State.gc (s : State) : EvalM State := do
  let g ← s.garbage
  let stale := s.staleLed
  let ll := s.ledLog.filter (fun p => !intsHas stale p.1)
  let msgs := factsMinus s.msgs g
  let done := s.done.map (fun d => d.filter (fun p => factsHas msgs p.m))
  return { s with ledLog := ll, msgs, done }

/-! ## Safety, step by step (B 632-712) -/

/-- B 634 (Go: `Comparable`). -/
def comparable (a b : List Entry) : EvalM Bool := orM (isPrefix a b) (isPrefix b a)

/-- B 636-638 (Go: `Matching`): for `k` in `1..Min(Len(a), Len(b))`, entries of equal terms are
equal and so are their predecessors' terms. -/
def matching (a b : List Entry) : Bool :=
  (List.range (min a.length b.length)).all (fun i =>
    if (a[i]!).term == (b[i]!).term then
      a[i]! == b[i]! && !(i > 0 && (a[i - 1]!).term != (b[i - 1]!).term)
    else true)

/-- B 643-668's `<<length, leader term, by follower>>`: the commit a step makes (Go:
`CommitRec`); `{}` is the Go's zero value. -/
structure CommitRec where
  c : Int := 0
  t : Int := 0
  follower : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- B 644 (Go: `State.LedRec`). -/
def State.ledRec (s : State) (k : Nat) (c : Int) : EvalM CommitRec := do
  pure { c, t := (← atE (s.log[k]!) c).term, follower := false }

/-- B 646-668 `CommitRec(n, ev)` (Go: `State.CommitRecOf`). -/
def State.commitRecOf (s : State) (n : Str) (ev : Event) : EvalM CommitRec := do
  let e ← ev.e_
  if (← andM (pure (e == go!"rpc.send"))
      (orM (do pure ((← ev.kind_) == go!"heartbeat")) (do pure ((← ev.kind_) == go!"append")))) then
    if s.over (← (← ev.req_).term_) then return {}
    if (← s.sendCommits (← s.ledLog.get (← (← ev.req_).term_)) (← (← ev.req_).commit_)
          (← (← ev.req_).term_)) then
      return (← s.ledRec (← s.idx n) (← (← ev.req_).commit_))
    return {}
  if (← andM (pure (e == go!"rpc.send")) (do pure ((← ev.kind_) == go!"snapshot"))) then
    if s.over (← (← ev.req_).term_) then return {}
    let r ← s.snapReq (← ev.req_)
    if (← s.sendCommits (← s.ledLog.get r.term) r.commit r.term) then
      return (← s.ledRec (← s.idx n) r.commit)
    return {}
  if e == go!"rpc.reply" then
    if (← orM (pure !(s.ready.has n)) <| orM (do pure ((← ev.kind_) == go!"timeoutnow"))
          (do pure (decide ((← ev.commit_) ≤ s.commitIndex[← s.idx n]!)))) then return {}
    if (← andM (do pure ((← ev.kind_) == go!"append")) <| andM (do (← ev.resp_).success_)
          (do pure (decide ((← ev.commit_) ≤ (← (← ev.req_).commit_))))) then
      return { c := ← ev.commit_, t := ← (← ev.req_).term_, follower := true }
    if (← andM (do pure ((← ev.kind_) == go!"snapshot")) <| andM (do (← ev.resp_).success_)
          (do pure (decide ((← ev.commit_) ≤ (← (← ev.req_).index_))))) then
      return { c := ← ev.commit_, t := ← (← ev.req_).term_, follower := true }
    return (← s.ledRec (← s.idx n) (← ev.commit_))
  if (← andM (pure (e == go!"fsm.apply")) <| andM (pure (s.ready.has n))
        (do s.lateApply (← s.idx n) ev)) then return {}
  if (← andM (pure (e == go!"fsm.apply" || e == go!"snap.store"))
        (orM (pure (e != go!"snap.store")) (do pure ((← ev.kind_) == go!"take")))) then
    let k ← s.idx n
    if (← ev.commit_) ≤ s.commitIndex[k]! then return {}
    if (← s.applyFollows k (← ev.commit_)) then
      match s.pending[k]! with
      | none => evalError "<<>>[1] (pending, CommitRec)"
      | some p => return { c := ← ev.commit_, t := p.term, follower := true }
    return (← s.ledRec k (← ev.commit_))
  return {}

/-- B 680-685, `Track`'s successor before its violations (Go: `Track` up to `v := s.Viol`): `ns`
with `chain'`, `termLen'`, `srvLen'`, for the step's commit `rec_` at server `k`, `newC` the log
prefix it commits (empty where no commit advances: `rec_.c ≤ 0`). -/
def State.trackOut (s : State) (ns : State) (rec_ : CommitRec) (k : Nat) (newC : List Entry) :
    EvalM State := do
  let adv := decide (rec_.c > 0)
  let ct := rec_.t
  let chain := if adv && decide (newC.length > s.chain.length) then newC else s.chain
  let out := { ns with chain }
  if adv then
    let old ← (if s.termLen.has ct then s.termLen.get ct else pure 0 : EvalM Int)
    return { out with termLen := s.termLen.with ct (imax old newC.length),
                      srvLen := setInt s.srvLen k (imax (s.srvLen[k]!) newC.length) }
  else
    return { out with termLen := s.termLen, srvLen := s.srvLen }

/-- B 687 `CommitSafety` broken (Go: `Track`'s `adv && !Comparable(s.Chain, newC)`). -/
def State.commitSafetyBad (s : State) (adv : Bool) (newC : List Entry) : EvalM Bool :=
  andM (pure adv) (notM (comparable s.chain newC))

/-- B 690-691 `StateMachineSafety` broken: an apply not on `chain'`. -/
def State.stateMachineSafetyBad (out : State) (ev : Event) : EvalM Bool :=
  andM (do pure ((← ev.e_) == go!"fsm.apply"))
    (notM (andM (do pure (decide ((← ev.index_) ≤ out.chain.length)))
      (do pure ((← atE out.chain (← ev.index_)) == (← ev.entry_)))))

/-- B 692-697 `LeaderCompleteness` broken: a leader of a later term without the new commit, or a
server just elected without a commit of an earlier term. -/
def State.leaderCompletenessBad (s out : State) (k : Nat) (adv : Bool) (ct : Int)
    (newC : List Entry) : EvalM Bool := do
  let mut lc := false
  if adv then
    lc ← anyM (List.range s.cfg.server.length) (fun j =>
      andM (pure (out.role[j]! == leader && decide (ct < out.currentTerm[j]!)))
        (notM (isPrefix newC (out.log[j]!))))
  if !lc && s.role[k]! != leader && out.role[k]! == leader then -- won
    lc ← anyM s.termLen (fun x =>
      andM (pure (decide (x.1 < out.currentTerm[k]!)))
        (notM (do isPrefix (← subSeq s.chain 1 x.2) (out.log[k]!))))
  return lc

/-- B 698-699 `LogMatching` broken: `k`'s changed log not matching another server's. -/
def State.logMatchingBad (s out : State) (k : Nat) (logChanged : Bool) : Bool :=
  logChanged &&
    (List.range s.cfg.server.length).any (fun b => b != k && !matching (out.log[k]!) (s.log[b]!))

/-- B 700-701 `CommittedEntriesPreserved` broken: `k`'s log without its committed prefix. -/
def State.committedEntriesPreservedBad (out : State) (k : Nat) (adv logChanged : Bool) : EvalM Bool :=
  andM (pure (logChanged || adv))
    (notM (do isPrefix (← subSeq out.chain 1 (out.srvLen[k]!)) (out.log[k]!)))

/-- `v` with the names of `l` whose condition holds, in order (Go: `Track`'s
`v = SetAdd(v, ..)` under each condition). -/
def violAdd (v : SSet) (l : List (Bool × Str)) : SSet :=
  l.foldl (fun v p => if p.1 then setAdd v p.2 else v) v

/-- B 686-712, the violations of `Track` (Go: `Track` from `v := s.Viol`): `viol'` for the
successor `out` (`trackOut`'s), each property's condition evaluated in the Go's order. -/
def State.trackViol (s out : State) (ev : Event) (rec_ : CommitRec) (k : Nat) (newC : List Entry)
    (restarted : Bool) : EvalM SSet := do
  let adv := decide (rec_.c > 0)
  let b1 ← s.commitSafetyBad adv newC
  -- Each apply is compared with chain, which covers the commit index.
  let b2 ← out.stateMachineSafetyBad ev
  let b3 ← s.leaderCompletenessBad out k adv rec_.t newC
  let logChanged := !entriesEqual (out.log[k]!) (s.log[k]!)
  let b4 := s.logMatchingBad out k logChanged
  let b5 ← out.committedEntriesPreservedBad k adv logChanged
  let b6 := !restarted && decide (out.currentTerm[k]! < s.currentTerm[k]!)
  let b7 := adv && rec_.follower && decide (rec_.c > (out.confirmed[k]!).index)
  -- Snapshot properties.
  let b8 := !(← isPrefix (out.snap[k]!) (out.log[k]!))
  let b9 ← andM (pure !(entriesEqual (out.snap[k]!) (s.snap[k]!))) (notM (isPrefix (out.snap[k]!) out.chain))
  let b10 := decide (out.base[k]! > (out.snap[k]!).length)
  let b11 := !restarted && decide (out.lastApplied[k]! < s.lastApplied[k]!)
  return violAdd s.viol [(b1, go!"CommitSafety"), (b2, go!"StateMachineSafety"),
    (b3, go!"LeaderCompleteness"), (b4, go!"LogMatching"), (b5, go!"CommittedEntriesPreserved"),
    (b6, go!"TermMonotonic"), (b7, go!"CommitBeyondConfirmed"), (b8, go!"SnapshotWithinLog"),
    (b9, go!"SnapshotCommitted"), (b10, go!"BaseWithinSnapshot"), (b11, go!"AppliedMonotonic")]

/-- B 670-712 (Go: `State.Track`): `ns` (the successor so far) with `chain'`, `termLen'`,
`srvLen'` (`trackOut`) and `viol'` (`trackViol`). -/
def State.track (s : State) (ns : State) (n : Str) (ev : Event) : EvalM State := do
  let rec_ ← s.commitRecOf n ev
  let k ← s.idx n
  let newC ← (if decide (rec_.c > 0) then subSeq (ns.log[k]!) 1 rec_.c else pure [] : EvalM (List Entry))
  let restarted := (← ev.e_) == go!"boot"
  let out ← s.trackOut ns rec_ k newC
  let v ← s.trackViol out ev rec_ k newC restarted
  return { out with viol := v }

/-! ## Notes (B 729-763) -/

/-- B 731-733 (Go: `State.Electing`). -/
def State.electing (s : State) (n : Str) (ev : Event) : EvalM Bool :=
  andM (do pure ((← ev.e_) == go!"stable.set")) <|
  andM (do pure ((← ev.key_) == go!"CurrentTerm")) <|
  andM (pure (s.ready.has n)) <|
  andM (do pure (s.role[← s.idx n]! == candidate))
    (do pure ((← (← ev.value_).int_) == s.currentTerm[← s.idx n]! + 1))

/-- B 761-763 (Go: `State.Notes`; `TransferNotes`, B 735-742, and `SnapshotNotes`, B 746-759):
the coverage notes of the step. -/
def State.notes (s : State) (n : Str) (ev : Event) : EvalM SSet := do
  let mut out : SSet := []
  let e ← ev.e_
  if (← andM (pure (e == go!"rpc.send")) <| andM (do pure ((← ev.kind_) == go!"timeoutnow"))
        (do pure (s.role[← s.idx n]! != leader))) then
    out := setAdd out go!"T-timeoutnow-late"
  if (← andM (pure (e == go!"role")) <| andM (do pure ((← ev.role_) == go!"candidate")) <|
        andM (pure (s.tn.has n)) <| andM (pure (s.ready.has n))
        (do pure (s.role[← s.idx n]! == leader))) then
    out := setAdd out go!"T-timeoutnow-to-leader"
  if (← andM (s.electing n ev) (do pure (s.transfer[← s.idx n]!))) then
    out := setAdd out go!"T-transfer-election"
  if (← andM (s.electing n ev) <| andM (pure s.cfg.preVote) (do pure !(s.transfer[← s.idx n]!))) then
    out := setAdd out go!"P-prevote-election"
  if (← andM (pure (e == go!"snap.store")) <| andM (do pure ((← ev.kind_) == go!"take"))
        (do pure (decide ((← ev.index_) > (s.snap[← s.idx n]!).length)))) then
    out := setAdd out go!"S-snapshot-taken"
  if (← andM (pure (e == go!"log.delete")) <| andM (pure (s.ready.has n)) <|
        andM (do pure (decide (s.junk[← s.idx n]! ≤ 0))) <|
        andM (do pure (decide ((← ev.to_) > s.base[← s.idx n]!)))
        (do pure (decide ((← ev.from_) ≤ s.base[← s.idx n]! + 1)))) then
    out := setAdd out go!"S-log-compacted"
  if (← andM (pure (e == go!"snap.store")) (do pure ((← ev.kind_) == go!"install"))) then
    out := setAdd out go!"S-snapshot-installed"
    if (← s.replaces n ev) then out := setAdd out go!"S-snapshot-replaces-log"
  if (← andM (pure (e == go!"boot")) <| andM (pure (s.ready.has n))
        (do pure (decide ((← bootSnapIndex ev) > 0)))) then
    out := setAdd out go!"S-restart-from-snapshot"
  if (← andM (pure (e == go!"rpc.reply")) <| andM (do pure ((← ev.kind_) == go!"append")) <|
        andM (notM (do (← ev.resp_).success_)) (pure (s.ready.has n))) then
    let k ← s.idx n
    if (← andM (do pure ((← (← ev.req_).term_) == s.currentTerm[k]!)) <|
          andM (pure ((s.snap[k]!).length != 0)) <|
          andM (do pure ((← (← ev.req_).prevLogIndex_) == (s.snap[k]!).length))
          (do pure ((← (← ev.req_).prevLogTerm_) ==
            (← atE (s.snap[k]!) (s.snap[k]!).length).term))) then
      out := setAdd out go!"S-rejected-after-snapshot"
  return out

/-! ## The step (B 765-790) -/

/-- B 773-777 `tn'` (Go: `Step`'s `ns.Tn`), `e` the report's event. -/
def State.stepTn (s : State) (n e : Str) (ev : Event) : EvalM SSet := do
  if (← andM (pure (e == go!"rpc.recv")) (do pure ((← ev.kind_) == go!"timeoutnow"))) then
    pure (setAdd s.tn n)
  else if (← andM (pure (e == go!"role")) (do pure ((← ev.role_) == go!"candidate"))) then
    pure (setRemove s.tn n)
  else if (← andM (pure (e == go!"rpc.reply")) (do pure ((← ev.kind_) == go!"timeoutnow"))) then
    pure (setRemove s.tn n)
  else if e == go!"boot" then pure (setRemove s.tn n)
  else pure s.tn

/-- B 778-786 `junk'` (Go: `Step`'s `ns.Junk`), `k` the position of `n`. -/
def State.stepJunk (s : State) (n e : Str) (k : Nat) (ev : Event) : EvalM (List Int) := do
  if (← andM (s.replaces n ev) (do pure (decide ((s.log[k]!).length ≥ (← ev.index_))))) then
    pure (setInt s.junk k (s.log[k]!).length)
  else if (← andM (pure (e == go!"log.delete")) <| andM (pure (decide (s.junk[k]! > 0)))
      (do pure ((← ev.to_) == s.junk[k]!))) then
    pure (setInt s.junk k (0 - s.junk[k]!))
  else if e == go!"boot" then do
    let j ← (if (← andM (pure (s.junk[k]! != 0)) <|
          andM (do pure ((← bootSnapIndex ev) == (s.snap[k]!).length))
          (do pure ((← ev.lastIndex_) == s.junkAt k))) then pure (s.junkAt k)
      else pure 0 : EvalM Int)
    pure (setInt s.junk k j)
  else pure s.junk

/-- B 765-790 (Go: `State.Step`) for event `ev`, from a state where `GC` is not due: its successor
and the step's notes (coverage notes, then the properties it violated), or `none` where no
successor takes `ev`. -/
def State.step (s : State) (ev : Event) : EvalM (Option (State × SSet)) := do
  if (← ev.e_) == go!"End" then return none
  match ← s.bind ev with
  | none => return none
  | some ns =>
    let n ← ev.node_
    let ns ← s.replied ns ev
    let ns ← s.track ns n ev
    let e ← ev.e_
    let tn ← s.stepTn n e ev
    let k ← s.idx n
    let junk ← s.stepJunk n e k ev
    let notes ← s.notes n ev
    -- Name each property violated at this step.
    let notes := notes.union (ns.viol.minus s.viol)
    return some ({ ns with tn, junk, i := s.i + 1 }, notes)

end HraftCheck
end EtcdGrove
end Perennial
