/-
**`decidedOrigin`** (Props. 17-18, an `Inv` conjunct; notes/epaxos-optimized-quorum-plan.md §11.4):
every accepted or committed non-Nop value (an Accept/Commit sent, or a replica's own acceptance or
commit) is a quorum's union of pre-accepts or has a recovery's `recAccept` event (l. 64, 73).

The conjunct is its own invariant (`Org S x v` reads only events, so it only grows). A step's new
values, by writer (per block, over a predicate `P` set at the top to the post-state's `Org`):
- `hAccept`/`hCommit` copy a message sent before (the induction hypothesis);
- the fast path: `FastCase` and FastQ.lean's `fast_new` give A-fastQ at the pre-state, whose `n - e`
  pre-acceptors all report the value (`union_of_fastQ`, Origin.lean's argument);
- the slow path (`SlowCase`, `slow_new`): A-lb PA (`lbPA_reachable`) at the pre-state, the
  coordinator's own pre-accept and its counted repliers, plus the delivered replier (new, as in
  `fast_new`), `n - f` of them; payloads by `initUnique`; `mergeAll_union` gives the union;
- `hAcceptReply`: A-lb ACCEPTED (`lbAcc_reachable`): the coordinator accepted `lb`'s value at `β`,
  and its record holds that value (both the event's and the Commits' value);
- `recoveryAccept`/`recoveryCommit` from a reply at ≥ ACCEPTED (l. 53-55, 77-78): the bookkeeping's
  replies are RecoverOKs (`RepInv`), A-rok 1 makes their values issued before (`ZSt`, carried
  through a handler by Reps.lean's `RK`, and `hPrepareReply`'s appended reply);
- `recoveryAcceptNop`: `noop` is a Nop (`LawfulEpCmd.noop_isNone`), so nothing to show;
- l. 64/73 (`recoveryAccept … true`): its own `recAccept` output (`ZOK`'s `RA`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Origin
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.LbAcc
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Laws

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

namespace OI

/-! ## Output and state predicates -/

/-- The value an output decides for an instance (`P x v`), if any. -/
def ZOut (P : InstId → Val C → Prop) : Out C → Prop
  | .ev (.accepted x _ v) => P x v
  | .ev (.committed x _ v) => P x v
  | .send _ (.accept m) => P m.x ⟨m.command, m.seq, m.deps⟩
  | .send _ (.commit m) => P m.x ⟨m.command, m.seq, m.deps⟩
  | _ => True

def AllZ (P : InstId → Val C → Prop) (os : List (Out C)) : Prop := ∀ o ∈ os, ZOut P o

/-- `os` logs a recovery's `recAccept x _ v`. -/
def RA (os : List (Out C)) (x : InstId) (v : Val C) : Prop := ∃ b, Out.ev (Ev.recAccept x b v) ∈ os

/-- A block's outputs: every decided value is `P`, or is `recAccept`ed in the same outputs. -/
def ZOK (P : InstId → Val C → Prop) (os : List (Out C)) : Prop :=
  AllZ (fun x v => P x v ∨ RA os x v) os

/-- A replica state: every reply at ≥ ACCEPTED a bookkeeping holds has a `P` value. -/
def ZSt (P : InstId → Val C → Prop) (σ : RState C) : Prop :=
  ∀ x r lb, σ.inst x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies,
    stACCEPTED ≤ e.status → P x ⟨e.command, e.seq, e.deps⟩

section Basics

variable {P Q : InstId → Val C → Prop}

theorem ZOut.mono (h : ∀ x v, P x v → Q x v) {o : Out C} (ho : ZOut P o) : ZOut Q o := by
  cases o with
  | send to m => cases m <;> first | exact h _ _ ho | trivial
  | repropose p => trivial
  | ev e => cases e <;> first | exact h _ _ ho | trivial

theorem AllZ.nil : AllZ P ([] : List (Out C)) := fun _ h => by cases h

theorem AllZ.append {o1 o2 : List (Out C)} (h1 : AllZ P o1) (h2 : AllZ P o2) : AllZ P (o1 ++ o2) :=
  fun o ho => (List.mem_append.mp ho).elim (h1 o) (h2 o)

theorem AllZ.single {o : Out C} (h : ZOut P o) : AllZ P [o] := fun o' ho => by
  rw [List.mem_singleton] at ho; subst ho; exact h

theorem allZ_sendAll {to : List Nat} {m : Msg C} (h : ∀ q, ZOut P (.send q m)) :
    AllZ P (sendAll to m) := fun o ho => by
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; exact h q

theorem ZOK.nil : ZOK P ([] : List (Out C)) := fun _ h => by cases h

theorem ZOK.append {o1 o2 : List (Out C)} (h1 : ZOK P o1) (h2 : ZOK P o2) : ZOK P (o1 ++ o2) := by
  intro o ho
  rcases List.mem_append.mp ho with ho | ho
  · exact (h1 o ho).mono (fun x v h =>
      Or.imp_right (fun ⟨b, hb⟩ => ⟨b, List.mem_append_left _ hb⟩) h)
  · exact (h2 o ho).mono (fun x v h =>
      Or.imp_right (fun ⟨b, hb⟩ => ⟨b, List.mem_append_right _ hb⟩) h)

theorem zok_of_all {os : List (Out C)} (h : AllZ P os) : ZOK P os :=
  fun o ho => (h o ho).mono (fun _ _ h => Or.inl h)

/-- Every decided value of `os` is `(x, v)`, which is `P` or `recAccept`ed in `os`. -/
theorem zok_of_val {os : List (Out C)} {x : InstId} {v : Val C} (hv : P x v ∨ RA os x v)
    (h : AllZ (fun y w => y = x ∧ w = v) os) : ZOK P os :=
  fun o ho => (h o ho).mono (fun y w ⟨h1, h2⟩ => by subst h1; subst h2; exact hv)

theorem ZSt.of_inst {σ σ' : RState C} (h : ZSt P σ) (he : σ'.inst = σ.inst) : ZSt P σ' := by
  intro x r lb hr; rw [he] at hr; exact h x r lb hr

theorem ZSt.of_rk {τ σ : RState C} (hS : ZSt P τ) (h : RK τ σ) : ZSt P σ := by
  intro x r lb hr hl e he hs
  rcases h x r lb hr hl with ⟨h0, -⟩ | ⟨r0, lb0, hr0, hl0, -, hp | ⟨m, hm, -⟩⟩
  · rw [h0] at he; cases he
  · rw [hp] at he; exact hS x r0 lb0 hr0 hl0 e he hs
  · cases hm

theorem ZSt.setInst {σ : RState C} (hS : ZSt P σ) (x : InstId) (r' : InstRec C)
    (hr : ∀ lb, r'.lb = some lb → ∀ e ∈ lb.prepareReplies, stACCEPTED ≤ e.status →
      P x ⟨e.command, e.seq, e.deps⟩) : ZSt P (σ.setInst x r') := by
  intro y r lb hy hl e he hs
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr lb hl e he hs
  · exact hS y r lb hy hl e he hs

/-- `hPrepareReply`'s append of the delivered reply `m`. -/
theorem ZSt.modLb_app {σ : RState C} (hS : ZSt P σ) {x : InstId} {r : InstRec C} {lb : LbRec C}
    (hr : σ.inst x = some r) (hl : r.lb = some lb) (m : PrepareReply C)
    (hm : stACCEPTED ≤ m.status → P x ⟨m.command, m.seq, m.deps⟩) :
    ZSt P (modLb σ x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) := by
  simp only [model.modLb, hr, hl]
  refine hS.setInst x _ (fun lb' hl' e he hs => ?_)
  simp only [Option.some.injEq] at hl'
  subst hl'
  rcases List.mem_append.mp he with he | he
  · exact hS x r lb hr hl e he hs
  · rw [List.mem_singleton] at he; subst he; exact hm hs

theorem acc_le_of_com {s : Nat} (h : s ≥ stCOMMITTED) : stACCEPTED ≤ s := by
  unfold stACCEPTED; unfold stCOMMITTED at h; omega

theorem acc_le_of_eq {s : Nat} (h : s = stACCEPTED) : stACCEPTED ≤ s := by
  subst h; exact Nat.le_refl _

end Basics

/-! ## The building blocks -/

section Blocks

variable {P : InstId → Val C → Prop}

/-- The Nop value is `P`. -/
abbrev NopP (P : InstId → Val C → Prop) : Prop := ∀ y, P y ⟨noop, 0, nilDeps⟩

theorem committedHere_allz (τ : RState C) (x : InstId) : AllZ P (committedHere τ x).2 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact AllZ.nil
    | skip
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  trivial

theorem recoveryAccept_z (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (fv : Bool) (hq : P x ⟨cmds, seq, deps⟩ ∨ fv = true) :
    ZOK P (recoveryAccept τ alive x cmds seq deps fv).2 := by
  unfold recoveryAccept
  split
  · split
    · next r hr lb hlb =>
      dsimp only
      refine zok_of_val (x := x) (v := ⟨cmds, seq, deps⟩) ?hv ?hall
      case hv =>
        rcases hq with hq | hq
        · exact Or.inl hq
        · subst hq
          exact Or.inr ⟨lb.lastTriedBallot, by simp⟩
      case hall =>
        refine AllZ.append (AllZ.append (AllZ.single ⟨rfl, rfl⟩) ?_)
          (allZ_sendAll (fun _ => ⟨rfl, rfl⟩))
        split
        · exact AllZ.single trivial
        · exact AllZ.nil
    · exact ZOK.nil
  · exact ZOK.nil

theorem recoveryAcceptNop_z (hn : NopP P) (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    ZOK P (recoveryAcceptNop τ alive x).2 :=
  recoveryAccept_z τ alive x _ _ _ _ (Or.inl (hn x))

theorem recoveryCommit_z (τ : RState C) (alive : Nat → Bool) (x : InstId) (cmds : List C)
    (seq : Int) (deps : List Int) (hq : P x ⟨cmds, seq, deps⟩) :
    ZOK P (recoveryCommit τ alive x cmds seq deps).2 := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine zok_of_val (x := x) (v := ⟨cmds, seq, deps⟩) (Or.inl hq) ?_
      exact AllZ.append (AllZ.append (AllZ.single ⟨rfl, rfl⟩) (committedHere_allz _ _))
        (allZ_sendAll (fun _ => ⟨rfl, rfl⟩))
    · exact ZOK.nil
  · exact ZOK.nil

theorem endWait_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : ZOK P p.2 := by
  unfold endWait at he
  dsimp only at he
  split at he
  · cases he
  next r hr =>
  split at he
  · cases he
  next lb hlb =>
  split at he
  · next e hfind =>
    have hmem : e ∈ lb.prepareReplies :=
      List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind)
    split at he
    · next hc =>
      injection he with he; subst he
      exact recoveryCommit_z τ alive x _ _ _ (hS x r lb hr hlb e hmem (acc_le_of_com hc))
    split at he
    · next hc =>
      injection he with he; subst he
      exact recoveryAccept_z τ alive x _ _ _ _ (Or.inl (hS x r lb hr hlb e hmem (acc_le_of_eq hc)))
    · injection he with he; subst he
      exact recoveryAcceptNop_z hn τ alive x
  · split at he
    · injection he with he; subst he
      exact recoveryAcceptNop_z hn τ alive x
    split at he
    · injection he with he; subst he
      exact recoveryAccept_z τ alive x _ _ _ _ (Or.inr rfl)
    split at he
    · injection he with he; subst he
      exact recoveryAcceptNop_z hn τ alive x
    · cases he

theorem checkWaitingPass_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool) :
    ZOK P (checkWaitingPass τ alive).2.1 := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => ZSt P acc.1 ∧ ZOK P acc.2.1)
    (fun (acc : RState C × List (Out C) × List InstId × Bool) (iid : InstId) =>
      match acc with
      | (σ, outs, still, pr) =>
        match (σ.inst iid).bind (·.lb) with
        | none => (σ, outs, still, true)
        | some lb =>
          if !lb.waiting then (σ, outs, still, true) else
          match recoveryLB σ iid lb.lastTriedBallot with
          | (σ, none) => (σ, outs, still, true)
          | (σ, some _) => match endWait σ alive iid with
            | some (σ, o) => (modLb σ iid (fun lb => { lb with waiting := false }), outs ++ o,
                              still, true)
            | none => (σ, outs, still ++ [iid], pr))
    τ.waitingRecoveries (τ, [], [], false) ⟨hS, ZOK.nil⟩ ?_
  · exact key.2
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb'⟩
        · dsimp only
          exact ⟨hacc.1.of_rk (recoveryLB_rk (RKm.refl σ1) hr), hacc.2⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have h3 := endWait_z hacc.1 hn alive iid he
            exact ⟨hacc.1.of_rk ((endWait_rk (RKm.refl σ2) alive iid he).modLb_flags _ _
              (fun _ => ⟨rfl, rfl⟩)), hacc.2.append h3⟩

theorem checkWaitingN_z (hn : NopP P) (alive : Nat → Bool) (k : Nat) {τ : RState C}
    (hS : ZSt P τ) : ZOK P (checkWaitingN alive k τ).2 := by
  induction k generalizing τ with
  | zero => exact ZOK.nil
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    have h1 := checkWaitingPass_z hS hn alive
    have h2 : ZSt P (checkWaitingPass τ alive).1 := hS.of_rk (checkWaitingPass_rk (RKm.refl τ) alive)
    split
    · exact h1.append (ih h2)
    · exact h1

theorem checkWaiting_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool) :
    ZOK P (checkWaiting τ alive).2 :=
  checkWaitingN_z hn alive _ hS

theorem validateHere_allz (τ : RState C) (x : InstId) (b : Int) (cmds : List C) (seq : Int)
    (deps : List Int) : AllZ P (validateHere τ x b cmds seq deps).2.2 := by
  unfold validateHere
  dsimp only
  exact AllZ.single trivial

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_z {σ : RState C} (hS : ZSt P σ) (hn : NopP P) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) (he : ZOut P (.ev e)) :
    ZOK P ([.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) := by
  have hc := checkWaiting_z (hS.of_rk ((wK_rk (RKm.refl σ) x k).waitingRecoveries
    ((wK σ x k).waitingRecoveries ++ [x]))) hn alive
  refine ZOK.append (zok_of_all (AllZ.append (AllZ.single he) ?_)) hc
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨q, _, rfl⟩ := ho
  trivial

theorem hValidateOK_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : ValidateOK) : ZOK P (hValidateOK τ alive m).2 := by
  unfold hValidateOK
  dsimp only
  have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact ZOK.nil
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
      (fun r0 lb0 h1 h2 => by
        rw [hrr] at h1; cases h1; rw [hlb] at h2; cases h2; exact ⟨rfl, rfl⟩)
    split
    · exact ZOK.nil
    split
    · exact ZOK.nil
    split
    · exact ZOK.nil
    have hm2 := hm.modLb_flags m.x (fun lb => { lb with validating := false }) (fun _ => ⟨rfl, rfl⟩)
    split
    · exact recoveryAccept_z _ alive m.x _ _ _ _ (Or.inr rfl)
    split
    · exact recoveryAcceptNop_z hn _ alive m.x
    have hm3 := hm2.modLb_flags m.x (fun lb => { lb with waiting := true }) (fun _ => ⟨rfl, rfl⟩)
    exact wait_tail_z (hS.of_rk hm3) hn m.x _ alive _ trivial

/-- The Validate phase's core (l. 58). -/
theorem rfq_tail_z {σa : RState C} (hS : ZSt P σa) (hn : NopP P) (alive : Nat → Bool)
    (x : InstId) (b : Int) (cmd : List C) (seq : Int) (deps : List Int) (sends : List (Out C))
    (hs : AllZ P sends) :
    ZOK P ((validateHere σa x b cmd seq deps).2.2 ++ sends ++
        (hValidateOK (validateHere σa x b cmd seq deps).1 alive
          (validateHere σa x b cmd seq deps).2.1).2) :=
  ZOK.append (zok_of_all (AllZ.append (validateHere_allz _ _ _ _ _ _) hs))
    (hValidateOK_z (hS.of_rk (validateHere_rk (RKm.refl σa) x b cmd seq deps)) hn alive _)

theorem recoverFromQuorum_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P)
    (alive : Nat → Bool) (x : InstId) : ZOK P (recoverFromQuorum τ alive x).2 := by
  unfold recoverFromQuorum
  rcases hl : (τ.inst x).bind (·.lb) with _ | lb0
  · exact ZOK.nil
  obtain ⟨r, hr, hrl⟩ := bind_lb_some hl
  have hmemQ : ∀ e, e ∈ lb0.prepareReplies.take lb0.qSize → stACCEPTED ≤ e.status →
      P x ⟨e.command, e.seq, e.deps⟩ := fun e he hs =>
    hS x r lb0 hr hrl e (List.mem_of_mem_take he) hs
  dsimp only
  split
  · next e hf =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
    have hp : e.status ≥ stCOMMITTED := by simpa using List.find?_some hf
    exact recoveryCommit_z τ alive x _ _ _ (hmemQ e hm (acc_le_of_com hp))
  split
  · next e hf =>
    have hm := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
    have hp : e.status = stACCEPTED := by simpa using List.find?_some hf
    exact recoveryAccept_z τ alive x _ _ _ _ (Or.inl (hmemQ e hm (acc_le_of_eq hp)))
  split
  · exact recoveryAcceptNop_z hn τ alive x
  split
  · exact recoveryAcceptNop_z hn τ alive x
  split
  · exact recoveryAcceptNop_z hn τ alive x
  refine rfq_tail_z (hS.of_rk ((RKm.refl τ).modLb x _ ?hf)) hn alive x _ _ _ _ _ ?hs
  case hf =>
    intro r1 lb1 h1 h2
    rw [hr] at h1; cases h1; rw [hrl] at h2; cases h2
    exact ⟨rfl, rfl⟩
  case hs =>
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨e, _, rfl⟩ := ho
    trivial

theorem hPrepareReply_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : PrepareReply C) (hm : stACCEPTED ≤ m.status → P m.x ⟨m.command, m.seq, m.deps⟩) :
    ZOK P (hPrepareReply τ alive m).2 := by
  unfold hPrepareReply
  dsimp only
  have h0 : ZSt P (τ.bumpRecv m.ballot) := hS.of_rk ((RKm.refl τ).bumpRecv m.ballot)
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact ZOK.nil
  · obtain ⟨he, r, hrr, hlb, -, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm1 := h0.modLb_app hrr hlb m hm
    split
    · exact ZOK.nil
    split
    · exact ZOK.nil
    split
    · exact checkWaiting_z hm1 hn alive
    split
    · exact ZOK.nil
    have hm2 := hm1.of_rk ((RKm.refl _).modLb_flags m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
      (fun _ => ⟨rfl, rfl⟩))
    exact ZOK.append (recoverFromQuorum_z hm2 hn alive m.x)
      (checkWaiting_z (hm2.of_rk (recoverFromQuorum_rk (RKm.refl _) alive m.x)) hn alive)

theorem hPrepare_z (τ : RState C) (m : Prepare) : ZOK P (hPrepare τ m).2 := by
  unfold hPrepare
  dsimp only
  split
  · exact ZOK.nil
  · exact zok_of_all (AllZ.single trivial)

theorem hRecover_z (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    ZOK P (hRecover τ alive x).2 := by
  refine zok_of_all ?_
  unfold hRecover
  repeat' split
  all_goals first
    | exact AllZ.nil
    | exact AllZ.append (AllZ.single trivial) (allZ_sendAll (fun _ => trivial))

theorem hPreAccept_z (τ : RState C) (m : PreAccept C) : ZOK P (hPreAccept τ m).2 := by
  unfold hPreAccept
  dsimp only
  split
  · exact ZOK.nil
  · refine zok_of_all (fun o ho => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> trivial

theorem hValidate_z (τ : RState C) (m : Accept C) : ZOK P (hValidate τ m).2 := by
  unfold hValidate
  dsimp only
  split
  · exact ZOK.nil
  · exact zok_of_all (AllZ.append (validateHere_allz _ _ _ _ _ _) (AllZ.single trivial))

theorem hPropose_z (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    ZOK P (hPropose τ alive props).2 := by
  unfold hPropose
  split
  · exact ZOK.nil
  · unfold startPhase1
    dsimp only
    exact zok_of_all (AllZ.append (AllZ.single trivial) (allZ_sendAll (fun _ => trivial)))

theorem hWaiting_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : Waiting) : ZOK P (hWaiting τ alive m).2 := by
  unfold hWaiting
  dsimp only
  split
  · exact ZOK.nil
  · have h1 : RK τ (getOrDefault τ m.x).1 := (RKm.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : RK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ rfl
      · exact h1
    exact checkWaiting_z (hS.of_rk h3) hn alive

theorem hCommit_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : Accept C) (hm : P m.x ⟨m.command, m.seq, m.deps⟩) : ZOK P (hCommit τ alive m).2 := by
  unfold hCommit
  dsimp only
  have h0 : RK τ (getOrDefault ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x).1 :=
    (((RKm.refl τ).bumpCrt _ _).bumpRecv _).getOrDefault m.x
  have hg := Mono.getOrDefault_snd_eq ((τ.bumpCrt m.x.q m.x.i).bumpRecv m.ballot) m.x
  split
  · exact ZOK.nil
  · split
    · exact ZOK.nil
    · refine ZOK.append (ZOK.append (zok_of_all (AllZ.single hm))
        (zok_of_all (committedHere_allz _ _))) (checkWaiting_z (hS.of_rk ?rk) hn alive)
      exact committedHere_rk ((h0.setInst_keep hg _ (by rfl)).updateConflicts _ _ _) _

theorem hAccept_z (τ : RState C) (m : Accept C) (hm : P m.x ⟨m.command, m.seq, m.deps⟩) :
    ZOK P (hAccept τ m).2 := by
  unfold hAccept
  dsimp only
  split
  · exact ZOK.nil
  · split
    · exact zok_of_all (AllZ.append AllZ.nil (AllZ.single trivial))
    · exact zok_of_all (AllZ.append (AllZ.single hm) (AllZ.single trivial))

theorem hAcceptReply_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : AcceptReply)
    (hacc : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.status = stACCEPTED →
      r.status < stCOMMITTED → r.bal ≤ lb.lastTriedBallot →
      P m.x ⟨r.cmds.getD [], r.seq, r.deps⟩ ∧ P m.x ⟨lb.cmds.getD [], lb.seq, lb.deps⟩) :
    ZOK P (hAcceptReply τ alive m).2 := by
  unfold hAcceptReply
  split
  · exact ZOK.nil
  · next r hr =>
    split
    · exact ZOK.nil
    · next lb hlb =>
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact ZOK.nil
      next hg1 =>
      split
      · exact ZOK.nil
      next hg2 =>
      split
      · exact ZOK.nil
      split
      · have hs : lb.status = stACCEPTED := Decidable.of_not_not (fun h => hg1 (Or.inl h))
        have hc : r.status < stCOMMITTED := Nat.not_le.mp (fun h => hg1 (Or.inr h))
        have hb : r.bal ≤ lb.lastTriedBallot := Int.not_lt.mp hg2
        obtain ⟨hp1, hp2⟩ := hacc r lb hr hlb hs hc hb
        refine ZOK.append (ZOK.append (ZOK.append (zok_of_all (AllZ.single hp1))
          (zok_of_all (committedHere_allz _ _))) (zok_of_all (allZ_sendAll (fun _ => hp2))))
          (checkWaiting_z (hS.of_rk ?rk) hn alive)
        exact committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _
      · exact ZOK.nil

/-- What `hPreAcceptReply` (reply `m`) checked before its slow path (l. 24-25), and the value it
accepts. -/
def SlowCase (τ : RState C) (m : PreAcceptReply) (v : Val C) : Prop :=
  ∃ r lb, τ.inst m.x = some r ∧ r.lb = some lb ∧ isPreAccepted lb.status = true ∧
    m.ballot = lb.lastTriedBallot ∧ slowQuorum - 1 ≤ lb.preAcceptOKs + 1 ∧
    v = ⟨lb.cmds.getD [], (mergeAttributes lb.seq lb.deps m.seq m.deps).1,
      (mergeAttributes lb.seq lb.deps m.seq m.deps).2⟩

theorem hPreAcceptReply_z {τ : RState C} (hS : ZSt P τ) (hn : NopP P) (alive : Nat → Bool)
    (m : PreAcceptReply) (hfast : ∀ v, FastCase τ m m.x v → P m.x v)
    (hslow : ∀ v, SlowCase τ m v → P m.x v) : ZOK P (hPreAcceptReply τ alive m).2 := by
  unfold hPreAcceptReply
  split
  · exact ZOK.nil
  · next r hr =>
    split
    · exact ZOK.nil
    · next lb hlb =>
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 : RK τ (τ.bumpRecv m.ballot) := (RKm.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact ZOK.nil
      split
      · exact ZOK.nil
      split
      · exact ZOK.nil
      rename_i hg3
      split
      · exact ZOK.nil
      rename_i hg4
      split
      · exact ZOK.nil
      rename_i hg5
      have hpaR : isPreAccepted r.status = true := by
        revert hg3; cases isPreAccepted r.status <;> simp
      split
      · rename_i hg6
        obtain ⟨hae, hok⟩ := hg6
        simp only [Bool.and_eq_true, beq_iff_eq, sameDeps] at hae
        obtain ⟨he0, hs1, hd1⟩ := hae
        have hF : P m.x ⟨lb.cmds.getD [], r.initSeq, r.initDeps.getD []⟩ :=
          hfast _ ⟨rfl, r, lb, hr, hlb, hpaR, pa_of_ne hg5, Decidable.of_not_not hg4, he0, hs1, hd1,
            hok, rfl⟩
        refine ZOK.append (ZOK.append (ZOK.append (zok_of_all ?ha)
          (zok_of_all (committedHere_allz _ _))) (checkWaiting_z (hS.of_rk ?rk) hn alive))
          (zok_of_all (allZ_sendAll (fun _ => hF)))
        case ha =>
          intro o ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact hF
          · trivial
        case rk => exact committedHere_rk (h0.setInst_lb hr' hlb _ _ (by rfl) (by rfl) (by rfl)) _
      split
      · rename_i hg7
        have hS' : P m.x ⟨lb.cmds.getD [], (mergeAttributes lb.seq lb.deps m.seq m.deps).1,
            (mergeAttributes lb.seq lb.deps m.seq m.deps).2⟩ :=
          hslow _ ⟨r, lb, hr, hlb, pa_of_ne hg5, Decidable.of_not_not hg4, hg7.1, rfl⟩
        exact zok_of_all (AllZ.append (AllZ.single hS') (allZ_sendAll (fun _ => hS')))
      · exact ZOK.nil

end Blocks

/-! ## The system invariant -/

/-- `v` for `x` is a quorum's union or a recovery's Validate-phase Accept, if not a Nop. -/
def Org (S : Sys C) (x : InstId) (v : Val C) : Prop :=
  isNop v.cmds = false → unionOfQuorum S x v ∨ ∃ p b', evAt S p (.recAccept x b' v)

theorem uq_mono {S S' : Sys C} {x : InstId} {v : Val C} (h : unionOfQuorum S x v)
    (he : ∀ a ∈ S.evs, a ∈ S'.evs) : unionOfQuorum S' x v := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := h
  refine ⟨Q, h1, h2, fun pv hpv => ?_, h4⟩
  obtain ⟨s, d, b, hb⟩ := h3 pv hpv
  exact ⟨s, d, b, he _ hb⟩

theorem Org.mono {S S' : Sys C} {x : InstId} {v : Val C} (h : Org S x v)
    (he : ∀ a ∈ S.evs, a ∈ S'.evs) : Org S' x v := by
  intro hn
  rcases h hn with h | ⟨p, b, hp⟩
  · exact Or.inl (uq_mono h he)
  · exact Or.inr ⟨p, b, he _ hp⟩

theorem org_nop [LawfulEpCmd C] (S : Sys C) : NopP (Org S) := by
  intro y h
  have h2 : isNop (noop : List C) = true := isNop_noop
  exact absurd (h.symm.trans h2) (by decide)

theorem org_apply {S T : Sys C} (hI : decidedOrigin S) (hTs : T.sent = S.sent)
    (hTe : T.evs = S.evs) (i : Nat) (σ : RState C) (os : List (Out C))
    (hk : ZOK (Org (T.apply i σ os)) os) : decidedOrigin (T.apply i σ os) := by
  have lift : ∀ a ∈ S.evs, a ∈ (T.apply i σ os).evs := fun a h => by
    simp only [Sys.apply_evs]; exact List.mem_append_left _ (hTe ▸ h)
  have hnew : ∀ x v, (Org (T.apply i σ os) x v ∨ RA os x v) → Org (T.apply i σ os) x v := by
    intro x v h
    rcases h with h | ⟨b, hb⟩
    · exact h
    · exact fun _ => Or.inr ⟨i, b, mem_apply_evs.mpr (Or.inr ⟨rfl, hb⟩)⟩
  intro x b v h
  rcases h with (⟨l, fr, to, hm⟩ | ⟨p, he⟩) | (⟨l, fr, to, hm⟩ | ⟨p, he⟩)
  · rcases mem_apply_sent.mp hm with hm | ⟨-, ho⟩
    · rw [hTs] at hm
      exact Org.mono (S := S) (hI x b v (Or.inl (Or.inl ⟨l, fr, to, hm⟩))) lift
    · exact hnew x v (hk _ ho)
  · rcases mem_apply_evs.mp he with he | ⟨-, ho⟩
    · rw [hTe] at he
      exact Org.mono (S := S) (hI x b v (Or.inl (Or.inr ⟨p, he⟩))) lift
    · exact hnew x v (hk _ ho)
  · rcases mem_apply_sent.mp hm with hm | ⟨-, ho⟩
    · rw [hTs] at hm
      exact Org.mono (S := S) (hI x b v (Or.inr (Or.inl ⟨l, fr, to, hm⟩))) lift
    · exact hnew x v (hk _ ho)
  · rcases mem_apply_evs.mp he with he | ⟨-, ho⟩
    · rw [hTe] at he
      exact Org.mono (S := S) (hI x b v (Or.inr (Or.inr ⟨p, he⟩))) lift
    · exact hnew x v (hk _ ho)

/-- The replies the replicas hold at the step's start: A-rok 1 and the induction hypothesis. -/
theorem zst_pre {S S' : Sys C} (hR : Reachable S) (hI : decidedOrigin S)
    (lift : ∀ a ∈ S.evs, a ∈ S'.evs) (i : Nat) : ZSt (Org S') (S.rs i) := by
  intro x r lb hr hl e hem hs
  obtain ⟨h1, -⟩ := (repInv_reachable S hR).st i x r lb hr hl
  obtain ⟨hx, -, hprov⟩ := h1 e hem
  have hrec : recReply S e := by
    rcases hprov with ⟨-, h⟩ | h
    · exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨_, _, h⟩
  have h2 := rok1_reachable S hR e hrec hs
  rw [hx] at h2
  exact Org.mono (S := S) (hI x _ _ h2) lift

/-- A-fastQ's quorum is a union (Origin.lean's `fastOrigin_reachable`, from `FastQ`). -/
theorem union_of_fastQ {S : Sys C} (hR : Reachable S) {x : InstId} {v : Val C} (hq : FastQ S x v) :
    unionOfQuorum S x v := by
  obtain ⟨h0, Pl, hnd, hlen, hP⟩ := hq
  obtain ⟨-, -, hl, -, hge⟩ := deps_reachable S hR (p := x.q) h0
  refine ⟨(x.q, v) :: Pl.map (fun p => (p, v)), ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_map]
    have hid : ((·.1) ∘ fun p => (p, v)) = (id : Nat → Nat) := rfl
    rw [hid, List.map_id, List.nodup_cons]
    exact ⟨fun hm => (hP _ hm).1 rfl, hnd⟩
  · simp only [List.length_cons, List.length_map]
    unfold slowQuorum
    unfold fastQuorumReplies at hlen
    ep_n
    omega
  · intro pv hpv
    rcases List.mem_cons.mp hpv with rfl | hpv
    · exact ⟨v.seq, v.deps, x.q, h0⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpv
      obtain ⟨-, s, d, he⟩ := hP p hp
      exact ⟨s, d, x.q, he⟩
  · apply Origin.unionDeps_same v.deps hl hge _ (by simp)
    intro e he
    simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨p, -, rfl⟩ <;> rfl

/-- The slow-path step: the delivered PreAcceptOK `a` (from `fr` to `to`) completes a slow quorum,
whose merge is the union of its pre-accepts' reported deps. -/
theorem slow_new {S : Sys C} (hR : Reachable S) {fr to : Nat} {a : PreAcceptReply}
    (hhead : Msg.preAcceptReply a ∈ S.net fr to) {v : Val C}
    (hc : SlowCase (S.rs to) a v) : unionOfQuorum S a.x v := by
  obtain ⟨r, lb, hr, hl, hpaL, hab, hok, rfl⟩ := hc
  obtain ⟨g1, g2, c, s0, d0, g3, g4, L, g5, g6, g7, g8, -⟩ :=
    lbPA_reachable S hR to a.x r lb hr hl hpaL
  subst g2
  have hsentA : (fr, a.x.q, Msg.preAcceptReply a) ∈ S.sent :=
    (ballotInv_reachable S hR).net fr a.x.q _ hhead
  have hfrto : fr ≠ a.x.q := (no_self_sends S hR _ _ _ hsentA).1
  obtain ⟨cf, sf, df, hef⟩ := (LbPA.paInv_reachable S hR).msg fr a.x.q a hsentA
  have hpx : LbPA.isPARx (C := C) a.x (Msg.preAcceptReply a) = true := by simp [LbPA.isPARx]
  have hnew : fr ∉ L.map (·.1) := by
    intro hm
    obtain ⟨pa, hpa, hpe⟩ := List.mem_map.mp hm
    obtain ⟨-, -, -, -, a4, -⟩ := g7 pa hpa
    have := a4 _ (hpe ▸ hhead)
    rw [hpx] at this; cases this
  have hpay : ∀ p c' s d w, (p, Ev.preAccepted a.x (a.x.q : Int) c' s d w) ∈ S.evs → c' = c :=
    fun p c' s d w he => (initUnique_reachable S hR p a.x.q a.x c' c s s0 d d0
      (Or.inl ⟨w, _, he⟩) (Or.inl ⟨_, _, g3⟩)).1
  obtain ⟨-, hl0, -, hge0, -⟩ := deps_reachable S hR (p := a.x.q) g3
  rw [g4, Option.getD_some]
  have hmap : ((L ++ [(fr, a)]).map (fun pa : Nat × PreAcceptReply =>
      (pa.1, (⟨c, pa.2.seq, pa.2.deps⟩ : Val C)))).map (·.1) = (L ++ [(fr, a)]).map (·.1) := by
    rw [List.map_map]; rfl
  refine ⟨(a.x.q, ⟨c, s0, d0⟩) :: (L ++ [(fr, a)]).map (fun pa : Nat × PreAcceptReply =>
      (pa.1, (⟨c, pa.2.seq, pa.2.deps⟩ : Val C))), ?_, ?_, ?_, ?_⟩
  · rw [List.map_cons, hmap, List.nodup_cons]
    refine ⟨fun hmem => ?_, ?_⟩
    · rw [List.map_append] at hmem
      rcases List.mem_append.mp hmem with h | h
      · obtain ⟨pa, hpa, hpe⟩ := List.mem_map.mp h
        exact (g7 pa hpa).1 hpe
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
        exact hfrto h.symm
    · rw [List.map_append]
      exact (List.perm_append_singleton _ _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, g6⟩)
  · simp only [List.length_cons, List.length_map, List.length_append, g5]
    omega
  · intro pv hpv
    rcases List.mem_cons.mp hpv with rfl | hpv
    · exact ⟨s0, d0, _, g3⟩
    · obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hpv
      rcases List.mem_append.mp hpa with hpa | hpa
      · obtain ⟨-, -, -, -, -, c', s, d, he⟩ := g7 pa hpa
        have := hpay _ _ _ _ _ he
        subst this
        exact ⟨s, d, _, he⟩
      · rw [List.mem_singleton] at hpa; subst hpa
        rw [hab, g1] at hef
        have := hpay _ _ _ _ _ hef
        subst this
        exact ⟨sf, df, _, hef⟩
  · have hu := Origin.mergeAll_union s0 d0 hl0 hge0 (L ++ [(fr, a)])
    have hm : LbPA.mergeAll s0 d0 (L ++ [(fr, a)]) = mergeAttributes (LbPA.mergeAll s0 d0 L).1
        (LbPA.mergeAll s0 d0 L).2 a.seq a.deps := by
      unfold LbPA.mergeAll; rw [List.foldl_append]; rfl
    rw [← g8] at hm
    rw [hm] at hu
    refine Eq.trans ?_ hu.symm
    rw [List.map_cons, List.map_map]
    rfl

theorem org_step [LawfulEpCmd C] {S S' : Sys C} (hR : Reachable S) (hI : decidedOrigin S)
    (hs : Step S S') : decidedOrigin S' := by
  have hG := hs.grows
  have lift : ∀ a ∈ S.evs, a ∈ S'.evs := fun a h => hG.evs.subset h
  have hpre : ∀ x b v, (acceptIssued S x b v ∨ commitIssued S x b v) → Org S' x v :=
    fun x b v h => Org.mono (S := S) (hI x b v h) lift
  have hn : NopP (Org S') := org_nop S'
  have hZ : ∀ j, ZSt (Org S') (S.rs j) := zst_pre hR hI lift
  cases hs with
  | propose i alive props _ _ _ => exact org_apply hI rfl rfl i _ _ (hPropose_z _ alive props)
  | deliver fr to alive m rest _ hnet =>
    have hhead : m ∈ S.net fr to := by rw [hnet]; exact List.mem_cons_self ..
    have hmem : (fr, to, m) ∈ S.sent := (ballotInv_reachable S hR).net fr to m hhead
    refine org_apply (T := ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C)) hI
      rfl rfl to _ _ ?_
    show ZOK _ (hMsg (S.rs to) alive m).2
    cases m with
    | prepare pm => exact hPrepare_z _ pm
    | prepareReply pm =>
      exact hPrepareReply_z (hZ to) hn alive pm (fun hs =>
        hpre _ _ _ (rok1_reachable S hR pm (Or.inl ⟨fr, to, hmem⟩) hs))
    | preAccept pm => exact hPreAccept_z _ pm
    | preAcceptReply pm =>
      refine hPreAcceptReply_z (hZ to) hn alive pm (fun v hc _ => ?_) (fun v hc _ => ?_)
      · exact Or.inl (uq_mono (union_of_fastQ hR (fast_new hR hhead hc)) lift)
      · exact Or.inl (uq_mono (slow_new hR hhead hc) lift)
    | accept am => exact hAccept_z _ am (hpre _ _ _ (Or.inl (Or.inl ⟨am.leaderId, fr, to, hmem⟩)))
    | acceptReply am =>
      refine hAcceptReply_z (hZ to) hn alive am (fun r lb hr hl hs hc hb => ?_)
      obtain ⟨-, hev, hrec⟩ := lbAcc_reachable S hR to am.x r lb hr hl hs
      have h1 : Org _ am.x ⟨lb.cmds.getD [], lb.seq, lb.deps⟩ :=
        hpre _ _ _ (Or.inl (Or.inr ⟨to, hev⟩))
      obtain ⟨-, hv⟩ := hrec hb hc
      refine ⟨?_, h1⟩
      show Org _ am.x (valOf r)
      rw [hv]; exact h1
    | commit am =>
      exact hCommit_z (hZ to) hn alive am (hpre _ _ _ (Or.inr (Or.inl ⟨am.leaderId, fr, to, hmem⟩)))
    | validate am => exact hValidate_z _ am
    | validateOK vm => exact hValidateOK_z (hZ to) hn alive vm
    | waiting w => exact hWaiting_z (hZ to) hn alive w
  | lose fr to m rest _ => exact hI
  | recover i alive x _ _ _ => exact org_apply hI rfl rfl i _ _ (hRecover_z _ alive x)
  | beLeader i _ => exact hI

theorem org_init (t : Bool) : decidedOrigin (Sys.init (C := C) t) := by
  intro x b v h
  rcases h with (⟨l, fr, to, hm⟩ | ⟨p, he⟩) | (⟨l, fr, to, hm⟩ | ⟨p, he⟩)
  all_goals first
    | (simp [Sys.init] at hm)
    | (simp [Sys.init, evAt] at he)

end OI

open OI in
/-- **`decidedOrigin`** (Props. 17-18, an `Inv` conjunct) holds of every reachable system. -/
theorem decidedOrigin_reachable [LawfulEpCmd C] (S : Sys C) (hR : Reachable S) :
    decidedOrigin S :=
  reachable_induction _ org_init (fun _ _ hR hI hs => org_step hR hI hs) S hR

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
