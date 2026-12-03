/-
Scenario replays (M1 of notes/epaxos-optimized-quorum-plan.md): executions of the model, run by
the kernel, that reach EPaxos*'s fast path, a recovery through Validate (l. 58-64), a Nop (l. 56)
and a Waiting (l. 67-68), each from the M0 Go scenario tests
(`examples/dsverify/epaxos-star/epaxos/star_scenarios_test.go`), adapted to the model's rules
(FIFO streams: a message the Go test drops is lost from its stream's head; a recovery only of an
instance the recovering replica knows, `Step.recover`). A check that the model is not vacuous: each
replay is a reachable system (`Reachable`) where the scenario's outcome holds.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.InvDefs

@[expose] public section

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

/-! ## Executing steps -/

section exec
variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- A step of a replay: the broadcasts' `alive` is the listed peers. -/
inductive Act (C : Type) where
  | propose (i : Nat) (alive : List Nat) (props : List (Proposal C))
  | deliver (fr to : Nat) (alive : List Nat)
  | lose (fr to : Nat)
  | recover (i : Nat) (alive : List Nat) (x : InstId)

def aliveOf (l : List Nat) : Nat → Bool := fun q => l.contains q

/-- One step, if its precondition holds. -/
def exec1 (S : Sys C) : Act C → Option (Sys C)
  | .propose i al ps =>
    if i < nR ∧ ps ≠ [] ∧ (∀ p ∈ ps, EpCmd.isNone p.cmd = false) then some (let r := hPropose (S.rs i) (aliveOf al) ps; S.apply i r.1 r.2)
    else none
  | .deliver fr to al =>
    if to < nR then
      match S.net fr to with
      | m :: rest => some (let S' := { S with net := upd S.net fr (upd (S.net fr) to rest) }
                           let r := hMsg (S'.rs to) (aliveOf al) m; S'.apply to r.1 r.2)
      | [] => none
    else none
  | .lose fr to =>
    match S.net fr to with
    | _ :: rest => some { S with net := upd S.net fr (upd (S.net fr) to rest) }
    | [] => none
  | .recover i al x =>
    if i < nR ∧ x.q < nR ∧ (x.i : Int) ≤ (S.rs i).crtInstance x.q then
      some (let r := hRecover (S.rs i) (aliveOf al) x; S.apply i r.1 r.2)
    else none

theorem exec1_step {S S' : Sys C} {a : Act C} (h : exec1 S a = some S') : Step S S' := by
  cases a with
  | propose i al ps =>
    simp only [exec1] at h
    split at h
    · rename_i hc; cases h; exact Step.propose S i _ ps hc.1 hc.2.1 hc.2.2
    · cases h
  | deliver fr to al =>
    simp only [exec1] at h
    by_cases hto : to < nR
    · simp only [hto, ↓reduceIte] at h
      cases hm : S.net fr to with
      | nil => rw [hm] at h; cases h
      | cons m rest => rw [hm] at h; cases h; exact Step.deliver S fr to _ m rest hto ⟨[], rest, hm, rfl⟩
    · simp [hto] at h
  | lose fr to =>
    simp only [exec1] at h
    split at h
    · rename_i m rest hm; cases h; exact Step.lose S fr to m rest ⟨[], rest, hm, rfl⟩
    · cases h
  | recover i al x =>
    simp only [exec1] at h
    split at h
    · rename_i hc; cases h; exact Step.recover S i _ x hc.1 hc.2.1 hc.2.2
    · cases h

/-- Steps in order. -/
def execAll (S : Sys C) : List (Act C) → Option (Sys C)
  | [] => some S
  | a :: as => (exec1 S a).bind (fun S' => execAll S' as)

theorem Reach.trans' {S1 S2 S3 : Sys C} (h1 : Reach S1 S2) (h2 : Reach S2 S3) : Reach S1 S3 := by
  induction h2 with
  | refl => exact h1
  | step _ _ _ hs ih => exact Reach.step _ _ _ ih hs

theorem execAll_reach : ∀ (as : List (Act C)) (S S' : Sys C), execAll S as = some S' → Reach S S'
  | [], S, S', h => by simp only [execAll] at h; cases h; exact Reach.refl S
  | a :: as, S, S', h => by
    simp only [execAll, Option.bind_eq_some_iff] at h
    obtain ⟨S1, h1, h2⟩ := h
    exact Reach.trans' (Reach.step _ _ _ (Reach.refl S) (exec1_step h1)) (execAll_reach as S1 S' h2)

/-- A replay whose final system passes `chk` exhibits a reachable system passing it. -/
theorem replay_sound (t : Bool) (as : List (Act C)) (chk : Sys C → Bool)
    (h : (execAll (Sys.init t) as).any chk = true) : ∃ S, Reachable S ∧ chk S = true := by
  cases hS : execAll (Sys.init t) as with
  | none => simp [hS] at h
  | some S => simp [hS] at h; exact ⟨S, ⟨t, execAll_reach _ _ _ hS⟩, h⟩

end exec

/-! ## A small command type -/

/-- Commands of the replays: puts and gets on a key, and Nop's `NONE`. -/
inductive TCmd where
  | put (k : Nat)
  | get (k : Nat)
  | none_
deriving DecidableEq

def TCmd.key : TCmd → Nat
  | .put k => k
  | .get k => k
  | .none_ => 0

instance : EpCmd TCmd where
  isGet := fun | .get _ => true | _ => false
  isPut := fun | .put _ => true | _ => false
  isScan := fun _ => false
  isNone := fun | .none_ => true | _ => false
  sameKey := fun a b => a.key == b.key
  conflict := fun a b => a.key == b.key && (match a, b with
    | .put _, _ => true | _, .put _ => true | _, _ => false)
  noopCmd := .none_

def pr (k : Nat) : Proposal TCmd := ⟨k, .put k⟩

/-- The instance `x` at replica `p`. -/
def instAt (S : Sys TCmd) (p : Nat) (x : InstId) : Option (InstRec TCmd) := (S.rs p).inst x

def hasEv (S : Sys TCmd) (f : Nat × Ev TCmd → Bool) : Bool := S.evs.any f

/-! ## N = 5, f = 2, e = 2 (fast quorum 3 of 5) -/

@[instance_reducible] def ep5 : EpN := ⟨5, 2, 2, by decide, by decide, by decide⟩

section five
attribute [local instance] ep5

/-- `TestStarValidationRecoversFastPath`, recovered by p2 (which knows 0.0) instead of p4: 0.0
(PUT 1) takes the fast path with p2 and p3; p1's Commit is lost; p2 recovers 0.0 with
Q = {p2, p4, p5}: `|R| = 1 = |Q| - e`, Validate, no invalidating instance (l. 64): 0.0 is
accepted and then committed with its fast-path value. -/
def actsFastValidate : List (Act TCmd) :=
  [ .propose 0 [1, 2] [pr 1],
    .deliver 0 1 [], .deliver 0 2 [],
    .deliver 1 0 [], .deliver 2 0 [],           -- the fast path at p1; its Commit sent to nobody
    .recover 1 [3, 4] ⟨0, 0⟩,
    .deliver 1 3 [], .deliver 1 4 [],           -- Prepare
    .deliver 3 1 [], .deliver 4 1 [],           -- RecoverOK: the quorum, Validate sent
    .deliver 1 3 [], .deliver 1 4 [],           -- Validate
    .deliver 3 1 [], .deliver 4 1 [3, 4],       -- ValidateOK: I = {}, Accept (l. 64)
    .deliver 1 3 [], .deliver 1 4 [],           -- Accept
    .deliver 3 1 [], .deliver 4 1 [] ]          -- AcceptOK: committed

def chkFastValidate (S : Sys TCmd) : Bool :=
  -- p1 committed 0.0 on the fast path, p2 by recovery, with one value
  hasEv S (fun e => match e with | (0, .fastCommit x _) => x == ⟨0, 0⟩ | _ => false) &&
  hasEv S (fun e => match e with | (1, .validated x _ _ _ _ inv) => x == ⟨0, 0⟩ && inv.isEmpty
                                 | _ => false) &&
  hasEv S (fun e => match e with | (1, .recAccept x _ _) => x == ⟨0, 0⟩ | _ => false) &&
  ((instAt S 0 ⟨0, 0⟩).map (fun r => (r.status, valOf r)) ==
    (instAt S 1 ⟨0, 0⟩).map (fun r => (r.status, valOf r))) &&
  ((instAt S 1 ⟨0, 0⟩).map (·.status) == some stCOMMITTED)

theorem replay_fast_validate :
    ∃ S : Sys TCmd, Reachable S ∧ chkFastValidate S = true :=
  replay_sound false actsFastValidate chkFastValidate (by decide +kernel)

/-- `waitSetup`, recovered by p3 (which knows 0.0) instead of p5, with the same quorum
{p3, p4, p5}: 3.0 (PUT 1) pre-accepted by p5 only, 0.0 (PUT 1) by p3 only; p3 recovers 0.0:
`|R| = 1 = |Q| - e`, Validate; p4 and p5 report 3.0 (conflicting, not committed, initial deps
without 0.0, its coordinator p4 in Q): p3 waits and sends Waiting(0.0, 1) (l. 67-68). -/
def actsWaiting : List (Act TCmd) :=
  [ .propose 3 [4] [pr 1], .deliver 3 4 [], .lose 4 3,
    .propose 0 [2] [pr 1], .deliver 0 2 [], .lose 2 0,
    .recover 2 [3, 4] ⟨0, 0⟩,
    .deliver 2 3 [], .deliver 2 4 [],
    .deliver 3 2 [], .deliver 4 2 [],
    .deliver 2 3 [], .deliver 2 4 [],
    .deliver 3 2 [], .deliver 4 2 [] ]

def chkWaiting (S : Sys TCmd) : Bool :=
  hasEv S (fun e => match e with | (2, .waitingSent x k) => x == ⟨0, 0⟩ && k == 1 | _ => false) &&
  ((((instAt S 2 ⟨0, 0⟩).bind (·.lb)).map (fun lb => (lb.waiting, lb.inv))) ==
    some (true, [(3, 0, stPREACCEPTED_EQ)])) &&
  ((S.rs 2).waitingRecoveries == [⟨0, 0⟩])

theorem replay_waiting : ∃ S : Sys TCmd, Reachable S ∧ chkWaiting S = true :=
  replay_sound false actsWaiting chkWaiting (by decide +kernel)

end five

/-! ## N = 3, f = 1, e = 1 -/

@[instance_reducible] def ep3 : EpN := ⟨3, 1, 1, by decide, by decide, by decide⟩

section three
attribute [local instance] ep3

/-- A Nop by l. 56 (`TestStarFigure4`'s shape at N = 3): 0.0 (PUT 1) pre-accepted by p2, whose
reply is lost; p2 recovers 0.0 with Q = {p2, p1}: the initial coordinator is in Q, so the
recovery accepts a Nop, and commits it with p1's AcceptOK; p1 then re-proposes its batch
(`committedHere`, l. 91-92). -/
def actsNop : List (Act TCmd) :=
  [ .propose 0 [1] [pr 1], .deliver 0 1 [], .lose 1 0,
    .recover 1 [0] ⟨0, 0⟩,
    .deliver 1 0 [], .deliver 0 1 [0],          -- RecoverOK from p1: Q = {p2, p1}, Nop (l. 56)
    .deliver 1 0 [], .deliver 0 1 [0],          -- Accept(Nop), AcceptOK: committed at p2
    .deliver 1 0 [] ]                           -- Commit(Nop) at p1: re-proposal

def chkNop (S : Sys TCmd) : Bool :=
  ((instAt S 1 ⟨0, 0⟩).map (fun r => (r.status, valOf r)) == some (stCOMMITTED, nopVal)) &&
  ((instAt S 0 ⟨0, 0⟩).map (fun r => (r.status, valOf r)) == some (stCOMMITTED, nopVal)) &&
  S.reproposed.any (fun e => e.1 == 0 && e.2 == pr 1)

theorem replay_nop : ∃ S : Sys TCmd, Reachable S ∧ chkNop S = true :=
  replay_sound false actsNop chkNop (by decide +kernel)

end three

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
