/-
Scenario replays of the gryff-star model (G1.1 of notes/epaxos-optimized-quorum-plan.md §14.4), as
EpaxosStar's `Model/Replay.lean` for M1: executions of the model, run by the kernel, that reach
EPaxos*'s fast path and a recovery through Validate, a Waiting, and l. 56's Nop, each a reachable
position of the Kahn network `gNet` (`kahn.Reach`) where the scenario's outcome holds. A check that
the model is not vacuous. The scenarios are G0's Go tests at N = 3 (f = 1, e = 1: fast and slow
quorums of 2; `examples/dsverify/gryff-star/src/gryff/star_recovery_test.go` and §13.4's explorer
runs, which reach Validate, ValidateOK and Waiting at N = 3).

A replay is a list of actions run by a simulator (`G`: the replicas' states, the messages in flight,
the events each replica took); a message the scenario never delivers simply stays in flight (the
bag network has no loss to model). The simulator is not trusted: its traces and schedule are
re-checked against `kahn.Enabled` (`enabledB`, `runSched`), and the outcome is read off the states
`runP` gives at the reached position.
-/
module

public import GryffStar.Proof.gryff.Model.Step

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.gryff.kahn

variable {N : Net}

/-- `Enabled`, as a Boolean. -/
def enabledB (T : Traces N) (p : Pos N) (i : Fin N.n) : Bool :=
  match (T i)[p i]? with
  | none => false
  | some e =>
    match runP N i ((T i).take (p i)) with
    | none => false
    | some (s, _) =>
      (N.step i s e).isSome &&
        (match N.recv e with
         | none => true
         | some m => decide ((recvd N ((T i).take (p i + 1))).count m ≤ sentCount T p i m))

theorem enabledB_sound {T : Traces N} {p : Pos N} {i : Fin N.n} (h : enabledB T p i = true) :
    Enabled T p i := by
  unfold enabledB at h
  split at h
  · cases h
  · rename_i e he
    split at h
    · cases h
    · rename_i s o hr
      simp only [Bool.and_eq_true] at h
      refine ⟨e, he, s, o, hr, h.1, ?_⟩
      intro m hm
      have h2 := h.2
      simp only [hm, decide_eq_true_eq] at h2
      exact h2

/-- Steps of the processes in `sched` from `p`, each checked enabled. -/
def runSched (T : Traces N) : Pos N → List (Fin N.n) → Option (Pos N)
  | p, [] => some p
  | p, i :: is => if enabledB T p i then runSched T (bump p i) is else none

theorem runSched_reach {T : Traces N} :
    ∀ {p q : Pos N} (is : List (Fin N.n)), Reach T p → runSched T p is = some q → Reach T q
  | p, q, [], hp, h => by
    simp only [runSched, Option.some.injEq] at h; subst h; exact hp
  | p, q, i :: is, hp, h => by
    simp only [runSched] at h
    split at h
    · rename_i he; exact runSched_reach is (Reach.step hp (enabledB_sound he)) h
    · cases h

end Perennial.gryff.kahn

namespace Perennial.gryff.model

open Perennial.gryff.kahn

/-! ## The simulator -/

section sim
variable [GrN]

/-- The simulator's global state: each replica's state, the messages in flight (destination,
message; oldest first), the events each replica took, the replicas in the order they stepped. -/
structure G where
  ss : List RState
  pend : List (Nat × Msg)
  tr : List (List Ev)
  sched : List Nat

def G.init : G :=
  { ss := (List.range nR).map RState.init, pend := [], tr := List.replicate nR [], sched := [] }

/-- The messages among a step's outputs. -/
def outSends : List Out → List (Nat × Msg)
  | [] => []
  | .send d m :: r => (d.val, m) :: outSends r
  | .ext _ :: r => outSends r

/-- Replica `i` takes event `e`, if its step is defined. -/
noncomputable def G.apply (g : G) (i : Nat) (e : Ev) : Option G :=
  if h : i < nR then
    match stepR ⟨i, h⟩ (g.ss.getD i default) e with
    | .ok (s', outs) =>
      some { ss := g.ss.set i s', pend := g.pend ++ outSends outs,
             tr := g.tr.set i (g.tr.getD i [] ++ [e]), sched := g.sched ++ [i] }
    | .error _ => none
  else none

/-- A message's kind (its codec kind word). -/
def Msg.kind : Msg → Nat
  | .read1 _ => 1 | .read2 _ => 2 | .read1Reply _ => 3 | .read2Reply _ => 4 | .write1 _ => 5
  | .write2 _ => 6 | .write1Reply _ => 7 | .write2Reply _ => 8 | .preAccept _ => 9
  | .preAcceptReply _ => 10 | .accept _ => 12 | .acceptReply _ => 13 | .commit _ => 14
  | .prepare _ => 15 | .prepareReply _ => 16 | .executed _ => 17 | .executeOverwrite _ => 18
  | .validate _ => 25 | .validateOK _ => 26 | .waiting _ => 27

abbrev kPA : Nat := 9
abbrev kPAR : Nat := 10
abbrev kA : Nat := 12
abbrev kAR : Nat := 13
abbrev kC : Nat := 14
abbrev kP : Nat := 15
abbrev kPR : Nat := 16
abbrev kV : Nat := 25
abbrev kVOK : Nat := 26

/-- A replay's action: a free event at a replica, or the delivery to replica `i` of the `n`-th
oldest message of kind `k` in flight to it. -/
inductive Act where
  | ev (i : Nat) (e : Ev)
  | dl (i k n : Nat)

/-- The index in `pend` of the `n`-th message of kind `k` to `i`. -/
def pendIdx (pend : List (Nat × Msg)) (i k n : Nat) : Option Nat :=
  let idx := (List.range pend.length).filter (fun j =>
    match pend[j]? with
    | some (d, m) => d == i && m.kind == k
    | none => false)
  idx[n]?

noncomputable def G.act (g : G) : Act → Option G
  | .ev i e => g.apply i e
  | .dl i k n =>
    match pendIdx g.pend i k n with
    | some j =>
      match g.pend[j]? with
      | some (_, m) => { g with pend := g.pend.eraseIdx j }.apply i (.msg m)
      | none => none
    | none => none

noncomputable def G.run (g : G) : List Act → Option G
  | [] => some g
  | a :: rest => (g.act a).bind (fun g' => g'.run rest)

/-- The simulator's traces, as `gNet`'s. -/
def G.traces (g : G) : Traces gNet := fun i => g.tr.getD i.val []

/-- The simulator's schedule, as `gNet`'s processes. -/
def G.schedF (g : G) : List (Fin gNet.n) :=
  g.sched.filterMap (fun i => if h : i < nR then some ⟨i, h⟩ else none)

/-- Replica `i`'s state at position `p` of traces `T`. -/
noncomputable def stAt (T : Traces gNet) (p : Pos gNet) (i : Nat) : Option RState :=
  if h : i < nR then
    (runP gNet ⟨i, h⟩ ((T ⟨i, h⟩).take (p ⟨i, h⟩))).map Prod.fst
  else none

/-- The replay `acts` reaches a position whose states pass `chk`. -/
noncomputable def replayOk (acts : List Act) (chk : (Nat → Option RState) → Bool) : Bool :=
  match G.init.run acts with
  | some g =>
    match runSched g.traces (fun _ => 0) g.schedF with
    | some p => chk (stAt g.traces p)
    | none => false
  | none => false

theorem replay_sound {acts : List Act} {chk : (Nat → Option RState) → Bool}
    (h : replayOk acts chk = true) :
    ∃ (T : Traces gNet) (p : Pos gNet), Reach T p ∧ chk (stAt T p) = true := by
  unfold replayOk at h
  split at h
  · rename_i g _
    split at h
    · rename_i p hp
      exact ⟨g.traces, p, runSched_reach _ Reach.zero hp, h⟩
    · cases h
  · cases h

/-- Instance `(q, i)` at replica `r`. -/
def instAt (st : Nat → Option RState) (r : Nat) (q i : w32) : Option Copy :=
  (st r).bind (fun s => s.inst q i)

/-- A copy's status and value. -/
def valOf (c : Copy) : w8 × List Cmd × w32 × Deps × ValTag := (c.status, c.cmds, c.seq, c.deps, c.base)

end sim

/-! ## N = 3 (f = 1, e = 1: fast and slow quorums of 2) -/

@[instance_reducible] def gr3 : GrN := ⟨3, by decide, by decide⟩

section three
attribute [local instance] gr3

/-- The client RMW `CAS(0, old, new)` with request id `rid` of client `cid` (no dependency). -/
def rmw (rid cid : w32) (old new : w64) : Ev := .rmw rid cid 0 noDep old new

/-- Fast path, then a recovery through Validate with an empty I (l. 63-64): 0.0 (client 1's CAS)
is pre-accepted unchanged by replica 1, whose reply makes the fast path at replica 0 (n - e = 2
votes); 0's Commits are never delivered. Replica 1 recovers 0.0 with Q = {1, 2} (2 knew nothing of
the instance): R = {1} (`|R| = 1 = |Q| - e`), Validate to 2, both ValidateOKs with I empty: Accept
(l. 64), committed with 2's AcceptOK, with the fast path's value. -/
def actsFastValidate : List Act :=
  [ .ev 0 (rmw 1 1 0 5),
    .dl 1 kPA 0,                   -- 1 pre-accepts 0.0 unchanged (PREACCEPTED_EQ)
    .dl 0 kPAR 0,                  -- fast path at 0; its Commits stay in flight
    .ev 1 (.recover 0 0),          -- 1 recovers 0.0: Recover to 0 and 2
    .dl 2 kP 0,                    -- 2 joins b, RecoverOK (status NONE)
    .dl 1 kPR 0,                   -- Q = {1, 2}, R = {1}: Validate to 2, own ValidateOK
    .dl 2 kV 0, .dl 1 kVOK 0,      -- I = {}: Accept (l. 64) to 2 and 0
    .dl 2 kA 0, .dl 1 kAR 0 ]      -- committed at 1

def chkFastValidate (st : Nat → Option RState) : Bool :=
  ((instAt st 0 0 0).map (·.status) == some St.COMMITTED) &&
  ((instAt st 1 0 0).map valOf == (instAt st 0 0 0).map valOf) &&
  -- 1 committed by its recovery, through validation (R = {1}, I empty)
  (((instAt st 1 0 0).bind (·.lb)).map (fun lb => (lb.ballot, lb.rmax, lb.inv.isEmpty, lb.status))
    == some (makeBallotLargerThan 1 0, 1, true, St.COMMITTED))

theorem replay_fast_validate :
    ∃ (T : Traces gNet) (p : Pos gNet), Reach T p ∧ chkFastValidate (stAt T p) = true :=
  replay_sound (acts := actsFastValidate) (by decide +kernel)

/-- A Waiting (l. 67-69): replica 1 proposes 1.0 (client 2), whose PreAccepts stay in flight; replica
0 proposes 0.0 (client 1), pre-accepted unchanged by 2 and changed by 1 (1.0 conflicts). Replica 1
recovers 0.0 with Q = {1, 2}: R = {2} (`|R| = 1 = |Q| - e`), Validate; 1 reports I = {1.0}
(conflicting, not committed, its initial deps without 0.0), whose initial leader 1 is in Q: no
Nop by l. 65, so 1 sends Waiting(0.0, 1) and waits (1.0's `waitingK` is 0, below n - f - e = 1). -/
def actsWaiting : List Act :=
  [ .ev 1 (rmw 1 2 0 7),           -- 1.0 at 1; its PreAccepts stay in flight
    .ev 0 (rmw 1 1 0 5),           -- 0.0 at 0
    .dl 2 kPA 1,                   -- 2 pre-accepts 0.0 unchanged
    .dl 1 kPA 0,                   -- 1 pre-accepts 0.0 changed (deps 1.0)
    .ev 1 (.recover 0 0),
    .dl 2 kP 0, .dl 1 kPR 0,       -- Q = {1, 2}, R = {2}: Validate; own I = {1.0}
    .dl 2 kV 0, .dl 1 kVOK 0 ]     -- I = {1.0}: Waiting(0.0, 1), the wait

def chkWaiting (st : Nat → Option RState) : Bool :=
  (((instAt st 1 0 0).bind (·.lb)).map (fun lb => (lb.waiting, lb.inv, lb.rmax))
    == some (true, [(1, 0, St.PREACCEPTED.signExtend 32)], 1)) &&
  ((instAt st 1 0 0).map (·.waitingK) == some 1) &&
  ((st 1).map (·.waitingRecoveries) == some [(0, 0)])

theorem replay_waiting :
    ∃ (T : Traces gNet) (p : Pos gNet), Reach T p ∧ chkWaiting (stAt T p) = true :=
  replay_sound (acts := actsWaiting) (by decide +kernel)

/-- A Nop by l. 56: 0.0 (client 1's CAS) pre-accepted by 1, whose reply stays in flight; 1 recovers
0.0 with Q = {1, 0}: the initial leader is in Q, so the recovery accepts a Nop, committed with 0's
AcceptOK; 0 commits it and re-proposes its client's proposal (`committedHere`, Fig. 8 l. 91-92). -/
def actsNop : List Act :=
  [ .ev 0 (rmw 1 1 0 5),
    .dl 1 kPA 0,                   -- 1 pre-accepts; its reply stays in flight
    .ev 1 (.recover 0 0),
    .dl 0 kP 0, .dl 1 kPR 0,       -- Q = {1, 0}: Accept(Nop) (l. 56)
    .dl 0 kA 0, .dl 1 kAR 0,       -- committed at 1
    .dl 0 kC 0 ]                   -- committed at 0: re-proposal

def chkNop (st : Nat → Option RState) : Bool :=
  ((instAt st 1 0 0).map (fun c => (c.status, c.cmds)) == some (St.COMMITTED, [])) &&
  ((instAt st 0 0 0).map (fun c => (c.status, c.cmds)) == some (St.COMMITTED, [])) &&
  ((st 0).map (·.proposeQ) ==
    some [{ cmdId := 1, client := 1, cmd := { op := opCAS, k := 0, v := 5, oldV := 0 } }])

theorem replay_nop :
    ∃ (T : Traces gNet) (p : Pos gNet), Reach T p ∧ chkNop (stAt T p) = true :=
  replay_sound (acts := actsNop) (by decide +kernel)

end three

end Perennial.gryff.model
