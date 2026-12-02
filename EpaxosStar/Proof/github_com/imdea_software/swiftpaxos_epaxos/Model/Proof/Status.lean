/-
Statuses only rise (notes/epaxos-optimized-quorum-plan.md §11.2, "Monotone state"): the `Inv`
conjuncts `stableDecided` (Inv. 4) and `abalDecided` (Inv. 5), for every reachable system.

No handler lowers an instance's status from ACCEPTED or above: every write either keeps the status
and `vbal` (bookkeeping, promises, payloads, `waitingK`), or sets the status to ACCEPTED or
COMMITTED, or pre-accepts, which `hPreAccept` does only at status NONE and `startPhase1` only on a
fresh instance (`ownRowFresh`, `Names.lean`). A `vbal` with `abal > 0` is written only with status
ACCEPTED or COMMITTED: a pre-accept's `vbal` is an initial ballot (the owner's `id`, or the
PreAccept's ballot `x.q`, both below `n`). Every acceptance and commit event is logged by the write
that makes its instance ACCEPTED or COMMITTED.

The handlers are proved in the style of `Names.lean` (`SK`, `SKP`; outputs at the final state).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Names

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- `x` is held, at status ACCEPTED or above. -/
def heldDec (σ : RState C) (x : InstId) : Prop := ∃ r, σ.inst x = some r ∧ stACCEPTED ≤ r.status

/-- Inv. 5 on one replica. -/
def AbalSt (σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → abal r.vbal > 0 → stACCEPTED ≤ r.status

/-- The instance of an acceptance or commit event. -/
def Ev.decOf : Ev C → Option InstId
  | .accepted x .. => some x
  | .committed x .. => some x
  | _ => none

def Out.decOf : Out C → Option InstId
  | .ev e => e.decOf
  | _ => none

/-- An output's acceptance or commit is held decided in `σ`. -/
def DecOut (σ : RState C) (o : Out C) : Prop := ∀ y, o.decOf = some y → heldDec σ y

/-- `σ` satisfies Inv. 5, and keeps every decided instance of `τ` decided. -/
def SK (τ σ : RState C) : Prop := AbalSt σ ∧ ∀ x, heldDec τ x → heldDec σ x

def SKP (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  SK τ p.1 ∧ ∀ o ∈ p.2, DecOut p.1 o

theorem DecOut.of_none {σ : RState C} {o : Out C} (h : o.decOf = none) : DecOut σ o :=
  fun y hy => by rw [h] at hy; cases hy

theorem DecOut.mono {σ σ' : RState C} (h : ∀ x, heldDec σ x → heldDec σ' x) {o : Out C}
    (ho : DecOut σ o) : DecOut σ' o := fun y hy => h y (ho y hy)

theorem decOf_sendAll {to : List Nat} {m : Msg C} {o : Out C} (ho : o ∈ sendAll to m) :
    o.decOf = none := by
  obtain ⟨q, _, rfl⟩ := mem_sendAll.mp ho; rfl

theorem abal_pos_lt {b : Int} (h : b < nR) : ¬ abal b > 0 := by
  unfold abal; simp [h]

theorem ucb_setInst_self (σ : RState C) (x y : InstId) (r : InstRec C) (q : Nat) (n : Int)
    (cmds : List C) (s : Int) :
    (updateConflicts ((σ.setInst x r).bumpCrt q n) cmds y s).inst x = some r := by simp

theorem evx {o : Out C} {x : InstId} (h : o.decOf = none ∨ o.decOf = some x) :
    ∀ y, o.decOf = some y → y = x := by
  intro y hy; rcases h with h | h <;> rw [h] at hy <;> simp_all

namespace SK

variable {τ σ υ : RState C}

theorem refl (h : AbalSt σ) : SK σ σ := ⟨h, fun _ h => h⟩

theorem trans (h : SK τ σ) (h' : SK σ υ) : SK τ υ := ⟨h'.1, fun x hx => h'.2 x (h.2 x hx)⟩

theorem of_inst (h : SK τ σ) {σ' : RState C} (hi : σ'.inst = σ.inst) : SK τ σ' := by
  refine ⟨fun x r hr => ?_, fun x hx => ?_⟩
  · rw [hi] at hr; exact h.1 x r hr
  · obtain ⟨r, hr, hs⟩ := h.2 x hx; exact ⟨r, by rw [hi]; exact hr, hs⟩

theorem bumpRecv (h : SK τ σ) (b : Int) : SK τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : SK τ σ) (q : Nat) (n : Int) : SK τ (σ.bumpCrt q n) := h.of_inst (by simp)
theorem updateConflicts (h : SK τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    SK τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : SK τ σ) (l : List InstId) :
    SK τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : SK τ σ) (f : Nat → Int) : SK τ { σ with crtInstance := f } := h.of_inst rfl

theorem setInst (h : SK τ σ) (x : InstId) (r : InstRec C)
    (hs : ∀ r0, σ.inst x = some r0 → stACCEPTED ≤ r0.status → stACCEPTED ≤ r.status)
    (ha : abal r.vbal > 0 → stACCEPTED ≤ r.status) : SK τ (σ.setInst x r) := by
  refine ⟨fun x' r' hr => ?_, fun x' hx => ?_⟩
  · simp only [setInst_inst, upd_apply] at hr
    split at hr
    · cases hr; exact ha
    · exact h.1 x' r' hr
  · obtain ⟨r1, hr1, hs1⟩ := h.2 x' hx
    by_cases he : x' = x
    · subst he; exact ⟨r, by simp, hs r1 hr1 hs1⟩
    · exact ⟨r1, by simp [upd_other _ _ _ _ he, hr1], hs1⟩

theorem setInst_keep (h : SK τ σ) {x : InstId} {r0 : InstRec C} (hx : σ.inst x = some r0)
    (r : InstRec C) (hst : r.status = r0.status) (hv : r.vbal = r0.vbal) :
    SK τ (σ.setInst x r) :=
  h.setInst x r (fun r1 h1 hs => by rw [hx] at h1; cases h1; rw [hst]; exact hs)
    (fun ha => by rw [hst]; rw [hv] at ha; exact h.1 x r0 hx ha)

theorem setInst_dec (h : SK τ σ) (x : InstId) (r : InstRec C) (hd : stACCEPTED ≤ r.status) :
    SK τ (σ.setInst x r) := h.setInst x r (fun _ _ _ => hd) (fun _ => hd)

theorem getOrDefault (h : SK τ σ) (x : InstId) : SK τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · rename_i hn
    exact h.setInst _ _ (fun r0 h0 _ => by rw [hn] at h0; cases h0)
      (fun ha => absurd ha (abal_pos_lt (by show (-1 : Int) < nR; omega)))

theorem modLb (h : SK τ σ) (x : InstId) (f : LbRec C → LbRec C) : SK τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ (by rfl) (by rfl)
    · exact h
  · exact h

end SK

namespace SKP

variable {τ σ : RState C}

theorem of (h : SK τ σ) {p : RState C × List (Out C)} (hk : SKP σ p) : SKP τ p :=
  ⟨h.trans hk.1, hk.2⟩

theorem of' (h : SK τ σ) {p : RState C × List (Out C)} (hk : AbalSt σ → SKP σ p) : SKP τ p :=
  of h (hk h.1)

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : SKP τ (σ1, o1))
    (h2 : SKP σ1 (σ2, o2)) : SKP τ (σ2, o1 ++ o2) :=
  ⟨h1.1.trans h2.1, fun o ho => (List.mem_append.mp ho).elim
    (fun h => DecOut.mono h2.1.2 (h1.2 o h)) (h2.2 o)⟩

theorem seq' {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : SKP τ (σ1, o1))
    (h2 : AbalSt σ1 → SKP σ1 (σ2, o2)) : SKP τ (σ2, o1 ++ o2) := seq h1 (h2 h1.1.1)

theorem nil (h : SK τ σ) : SKP τ (σ, []) := ⟨h, fun _ h => by cases h⟩

theorem pre {l os : List (Out C)} (he : ∀ o ∈ l, o.decOf = none) (h : SKP τ (σ, os)) :
    SKP τ (σ, l ++ os) :=
  ⟨h.1, fun o ho => (List.mem_append.mp ho).elim (fun h => DecOut.of_none (he o h)) (h.2 o)⟩

end SKP

/-! ## The building blocks -/

theorem committedHere_sk {τ : RState C} (h : AbalSt τ) (x : InstId) :
    SKP τ (committedHere τ x) := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact SKP.nil (SK.refl h)
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  refine ⟨(SK.refl h).setInst_keep hr _ (by rfl) (by rfl), fun o ho => ?_⟩
  simp only [List.mem_map] at ho
  obtain ⟨p, _, rfl⟩ := ho
  exact DecOut.of_none rfl

theorem recoveryAccept_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    SKP τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · refine ⟨(((SK.refl h).setInst_dec _ _ (by simp [stACCEPTED])).bumpCrt _ _).updateConflicts
        _ _ _, fun o ho y hy => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; simp only [Out.decOf, Ev.decOf, Option.some.injEq] at hy; subst hy
        exact ⟨_, ucb_setInst_self .., by simp [stACCEPTED]⟩
      · split at ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho
          simp [Out.decOf, Ev.decOf] at hy
        · cases ho
      · unfold bcastAcceptOf at ho; rw [decOf_sendAll ho] at hy; cases hy
    · exact SKP.nil (SK.refl h)
  · exact SKP.nil (SK.refl h)

theorem commit_chain1 {τ σ1 : RState C} (hS : SK τ σ1) {x : InstId} (hd : heldDec σ1 x)
    {os : List (Out C)}
    (hos : ∀ o ∈ os, (∀ y, o.decOf = some y → y = x) ∨ o ∈ (committedHere σ1 x).2) :
    SKP τ ((committedHere σ1 x).1, os) := by
  have hc := committedHere_sk hS.1 x
  refine ⟨hS.trans hc.1, fun o ho y hy => ?_⟩
  rcases hos o ho with h | h
  · rw [h y hy]; exact hc.1.2 x hd
  · exact hc.2 o h y hy

theorem recoveryCommit_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    SKP τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      refine commit_chain1 ((((SK.refl h).setInst_dec _ _ (by simp [stACCEPTED, stCOMMITTED])).bumpCrt _ _).updateConflicts _ _ _)
        ⟨_, ucb_setInst_self .., by simp [stACCEPTED, stCOMMITTED]⟩ ?_
      intro o ho
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (evx (by simp [Out.decOf, Ev.decOf]))
      · exact Or.inr ho
      · unfold bcastCommitOf at ho; exact Or.inl (evx (Or.inl (decOf_sendAll ho)))
    · exact SKP.nil (SK.refl h)
  · exact SKP.nil (SK.refl h)

theorem endWait_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : SKP τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_sk h .. | exact recoveryAccept_sk h ..)

theorem recoveryLB_sk {τ : RState C} (h : AbalSt τ) (x : InstId) (b : Int) :
    SK τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with rfl | ⟨r, lb, hr, hlb, rfl⟩
    · exact SK.refl h
    · exact (SK.refl h).setInst_keep hr _ (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact SK.refl h

theorem recoveryLB_sk_of {τ τ' : RState C} (h : AbalSt τ) {x : InstId} {b : Int}
    {o : Option (LbRec C)} (hh : recoveryLB τ x b = (τ', o)) : SK τ τ' := by
  have := recoveryLB_sk h x b; rw [hh] at this; exact this

theorem checkWaitingPass_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) :
    SKP τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => SKP τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) (SKP.nil (SK.refl h)) ?_
  · exact ⟨key.1.waitingRecoveries _, key.2⟩
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          have hk := recoveryLB_sk_of hacc.1.1 hr
          exact ⟨hacc.1.trans hk, fun o ho => DecOut.mono hk.2 (hacc.2 o ho)⟩
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            have hk := SKP.seq hacc (endWait_sk hacc.1.1 alive iid he)
            have hm := (SK.refl hk.1.1).modLb iid (fun lb => { lb with waiting := false })
            exact ⟨hk.1.trans hm, fun o ho => DecOut.mono hm.2 (hk.2 o ho)⟩

theorem checkWaitingN_sk (alive : Nat → Bool) (k : Nat) {τ : RState C} (h : AbalSt τ) :
    SKP τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact SKP.nil (SK.refl h)
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact SKP.seq (checkWaitingPass_sk h alive) (ih (checkWaitingPass_sk h alive).1.1)
    · have := checkWaitingPass_sk h alive
      simpa using this

theorem checkWaiting_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) :
    SKP τ (checkWaiting τ alive) :=
  checkWaitingN_sk alive _ h

theorem commit_chain2 {τ σ1 : RState C} (hS : SK τ σ1) {x : InstId} (hd : heldDec σ1 x)
    (alive : Nat → Bool) {os : List (Out C)}
    (hos : ∀ o ∈ os, (∀ y, o.decOf = some y → y = x) ∨ o ∈ (committedHere σ1 x).2 ∨
      o ∈ (checkWaiting (committedHere σ1 x).1 alive).2) :
    SKP τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) := by
  have hc := committedHere_sk hS.1 x
  have hw := checkWaiting_sk hc.1.1 alive
  refine ⟨(hS.trans hc.1).trans hw.1, fun o ho y hy => ?_⟩
  rcases hos o ho with h | h | h
  · rw [h y hy]; exact hw.1.2 x (hc.1.2 x hd)
  · exact hw.1.2 y (hc.2 o h y hy)
  · exact hw.2 o h y hy

theorem validateHere_sk {τ : RState C} (h : AbalSt τ) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) :
    SK τ (validateHere τ x b cmds seq deps).1 ∧
      ∀ o ∈ (validateHere τ x b cmds seq deps).2.2, o.decOf = none := by
  unfold validateHere
  dsimp only
  have h1 := (SK.refl h).getOrDefault x
  have h2 := Mono.getOrDefault_snd_eq τ x
  refine ⟨((h1.setInst_keep h2 _ (by rfl) (by rfl)).bumpCrt _ _).updateConflicts _ _ _, ?_⟩
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  subst ho; rfl

theorem waitingK_sk {τ σ : RState C} (h : SK τ σ) (x : InstId) (k : Int) :
    SK τ (match σ.inst x with
      | some r => if k > r.waitingK then σ.setInst x { r with waitingK := k } else σ
      | none => σ) := by
  split
  · rename_i r hr
    split
    · exact h.setInst_keep hr _ (by rfl) (by rfl)
    · exact h
  · exact h

/-! ## The handlers -/

theorem hPrepare_sk {τ : RState C} (h : AbalSt τ) (m : Prepare) : SKP τ (hPrepare τ m) := by
  unfold hPrepare
  dsimp only
  have h0 := ((SK.refl h).bumpRecv m.ballot).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq (τ.bumpRecv m.ballot) m.x
  split
  · exact SKP.nil h0
  · refine ⟨h0.setInst_keep h2 _ (by rfl) (by rfl), fun o ho => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    subst ho; exact DecOut.of_none rfl

theorem hValidate_sk {τ : RState C} (h : AbalSt τ) (m : Accept C) : SKP τ (hValidate τ m) := by
  unfold hValidate
  dsimp only
  have h0 := ((SK.refl h).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact SKP.nil h0
  · have hv := validateHere_sk h0.1 m.x m.ballot m.command m.seq m.deps
    refine ⟨h0.trans hv.1, fun o ho => DecOut.of_none ?_⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact hv.2 o ho
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl

theorem hWaiting_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (m : Waiting) :
    SKP τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact SKP.nil (SK.refl h)
  · have h1 := (SK.refl h).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : SK τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_keep h2 _ (by rfl) (by rfl)
      · exact h1
    exact SKP.of' h3 (fun hs => checkWaiting_sk hs alive)

theorem hCommit_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (m : Accept C) :
    SKP τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((SK.refl h).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact SKP.nil h0
  · split
    · exact SKP.nil h0
    · refine commit_chain2 ((h0.setInst_dec _ _ (by simp [stACCEPTED, stCOMMITTED])).updateConflicts _ _ _)
        ⟨_, updateConflicts_setInst_self .., by simp [stACCEPTED, stCOMMITTED]⟩ alive ?_
      intro o ho
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with (ho | ho) | ho
      · subst ho; exact Or.inl (evx (by simp [Out.decOf, Ev.decOf]))
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr ho)

theorem hAccept_sk {τ : RState C} (h : AbalSt τ) (m : Accept C) : SKP τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((SK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact SKP.nil h0
  · split
    · refine ⟨h0, fun o ho => DecOut.of_none ?_⟩
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · refine ⟨(h0.setInst_dec _ _ (by simp [stACCEPTED])).updateConflicts _ _ _, fun o ho y hy => ?_⟩
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      rcases ho with rfl | rfl
      · simp only [Out.decOf, Ev.decOf, Option.some.injEq] at hy; subst hy
        exact ⟨_, updateConflicts_setInst_self .., by simp [stACCEPTED]⟩
      · cases hy

theorem hAcceptReply_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (m : AcceptReply) :
    SKP τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact SKP.nil (SK.refl h)
  · rename_i r hr
    split
    · exact SKP.nil (SK.refl h)
    · rename_i lb hlb
      have h0 := (SK.refl h).bumpRecv m.ballot
      dsimp only
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · refine commit_chain2 (h0.setInst_dec _ _ (by simp [stACCEPTED, stCOMMITTED]))
          ⟨_, setInst_inst_self .., by simp [stACCEPTED, stCOMMITTED]⟩ alive ?_
        intro o ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ((ho | ho) | ho) | ho
        · subst ho; exact Or.inl (evx (by simp [Out.decOf, Ev.decOf]))
        · exact Or.inr (Or.inl ho)
        · unfold bcastCommitOf at ho; exact Or.inl (evx (Or.inl (decOf_sendAll ho)))
        · exact Or.inr (Or.inr ho)
      · have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
        exact ⟨h0.setInst_keep hr' _ (by rfl) (by rfl), fun _ h => by cases h⟩

theorem hPreAcceptReply_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool)
    (m : PreAcceptReply) : SKP τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact SKP.nil (SK.refl h)
  · rename_i r hr
    split
    · exact SKP.nil (SK.refl h)
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (SK.refl h).bumpRecv m.ballot
      dsimp only
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · exact SKP.nil h0
      split
      · refine commit_chain2 (h0.setInst_dec _ _ (by simp [stACCEPTED, stCOMMITTED]))
          ⟨_, setInst_inst_self .., by simp [stACCEPTED, stCOMMITTED]⟩ alive ?_
        intro o ho
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with (((ho | ho) | ho) | ho) | ho
        · subst ho; exact Or.inl (evx (by simp [Out.decOf, Ev.decOf]))
        · subst ho; exact Or.inl (evx (by simp [Out.decOf, Ev.decOf]))
        · exact Or.inr (Or.inl ho)
        · exact Or.inr (Or.inr ho)
        · unfold bcastCommitOf at ho; exact Or.inl (evx (Or.inl (decOf_sendAll ho)))
      split
      · refine ⟨h0.setInst_dec _ _ (by simp [stACCEPTED]), fun o ho y hy => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with ho | ho
        · subst ho; simp only [Out.decOf, Ev.decOf, Option.some.injEq] at hy; subst hy
          exact ⟨_, setInst_inst_self .., by simp [stACCEPTED]⟩
        · unfold bcastAcceptOf at ho; rw [decOf_sendAll ho] at hy; cases hy
      · exact ⟨h0.setInst_keep hr' _ (by rfl) (by rfl), fun _ h => by cases h⟩

theorem hValidateOK_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (m : ValidateOK) :
    SKP τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (SK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SKP.nil (h0.trans (recoveryLB_sk_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact SKP.nil h0
    split
    · exact SKP.nil h0
    split
    · exact SKP.nil hm
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact SKP.of' hm2 (fun hs => recoveryAccept_sk hs _ _ _ _ _ _)
    split
    · exact SKP.of' hm2 (fun hs => recoveryAccept_sk hs _ _ _ _ _ _)
    have hm3 := hm2.modLb m.x (fun lb => { lb with waiting := true })
    rw [List.append_assoc]
    refine SKP.pre ?_ (SKP.pre ?_
      (SKP.of' ((waitingK_sk hm3 m.x _).waitingRecoveries _) (fun hs => checkWaiting_sk hs alive)))
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; subst ho; rfl
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl

theorem recoverFromQuorum_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (x : InstId) :
    SKP τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  split
  · exact SKP.nil (SK.refl h)
  · dsimp only
    split
    · exact recoveryCommit_sk h ..
    split
    · exact recoveryAccept_sk h ..
    split
    · exact recoveryAccept_sk h ..
    split
    · exact recoveryAccept_sk h ..
    split
    · exact recoveryAccept_sk h ..
    rw [List.append_assoc]
    refine SKP.pre (fun o ho => ?_) (SKP.pre ?_ ?_)
    · exact (validateHere_sk ((SK.refl h).modLb x _).1 _ _ _ _ _).2 o ho
    · intro o ho; simp only [List.mem_map] at ho; obtain ⟨q, _, rfl⟩ := ho; rfl
    · exact SKP.of' (((SK.refl h).modLb x _).trans
        (validateHere_sk ((SK.refl h).modLb x _).1 _ _ _ _ _).1)
        (fun hs => hValidateOK_sk hs alive _)

theorem hPrepareReply_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool)
    (m : PrepareReply C) : SKP τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (SK.refl h).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact SKP.nil (h0.trans (recoveryLB_sk_of h0.1 hr))
  · obtain ⟨he, r, hrr, hlb, -, -, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact SKP.nil h0
    split
    · exact SKP.nil h0
    split
    · exact SKP.of' hm (fun hs => checkWaiting_sk hs alive)
    split
    · exact SKP.nil hm
    have hm2 := hm.modLb m.x
      (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    exact SKP.seq' (SKP.of' hm2 (fun hs => recoverFromQuorum_sk hs alive m.x))
      (fun hs => checkWaiting_sk hs alive)

theorem hRecover_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (x : InstId) :
    SKP τ (hRecover τ alive x) := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), SK τ τ0 → τ0.inst x = some r0 →
      SKP τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)) := by
    intro τ0 r0 stop h0 hr0
    split
    · exact SKP.nil h0
    · split
      · exact SKP.nil h0
      · refine ⟨h0.setInst_keep hr0 _ (by rfl) (by rfl), fun o ho => DecOut.of_none ?_⟩
        simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
        rcases ho with rfl | ho
        · rfl
        · unfold bcastPrepare at ho; exact decOf_sendAll ho
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((SK.refl h).setInst _ _ (fun r0 h0 _ => by rw [hh] at h0; cases h0)
      (fun ha => absurd ha (abal_pos_lt (by show (-1 : Int) < nR; omega)))) (by simp)
  · exact key _ _ _ (SK.refl h) hh

theorem hMsg_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (m : Msg C)
    (hnp : ∀ a, m ≠ .preAccept a) : SKP τ (hMsg τ alive m) := by
  cases m with
  | prepare m => exact hPrepare_sk h m
  | prepareReply m => exact hPrepareReply_sk h alive m
  | preAccept m => exact absurd rfl (hnp m)
  | preAcceptReply m => exact hPreAcceptReply_sk h alive m
  | accept m => exact hAccept_sk h m
  | acceptReply m => exact hAcceptReply_sk h alive m
  | commit m => exact hCommit_sk h alive m
  | validate m => exact hValidate_sk h m
  | validateOK m => exact hValidateOK_sk h alive m
  | waiting m => exact hWaiting_sk h alive m

theorem hPreAccept_sk {τ : RState C} (h : AbalSt τ) (m : PreAccept C) (hq : m.x.q < nR) :
    SKP τ (hPreAccept τ m) := by
  unfold hPreAccept
  dsimp only
  have h0 := (((SK.refl h).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  have h2 := Mono.getOrDefault_snd_eq ((τ.bumpRecv m.ballot).bumpCrt m.x.q m.x.i) m.x
  split
  · exact SKP.nil h0
  · rename_i hc
    simp only [not_or, Bool.not_eq_false, ne_eq, Classical.not_not] at hc
    have hb : m.ballot = (m.x.q : Int) := by
      have := hc.1; simpa [isInitialBallot] using this
    refine ⟨(h0.setInst _ _ (fun r0 h0' hs => ?_) (fun ha => ?_)).updateConflicts _ _ _,
      fun o ho => DecOut.of_none ?_⟩
    · rw [h2] at h0'; cases h0'; rw [hc.2.2] at hs; simp [stACCEPTED, stNONE] at hs
    · exact absurd ha (abal_pos_lt (by show m.ballot < nR; omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> rfl

theorem hPropose_sk {τ : RState C} (h : AbalSt τ) (alive : Nat → Bool) (props : List (Proposal C))
    (hid : τ.id < nR) (hlow : -1 ≤ τ.crtInstance τ.id)
    (hfr : ∀ i : Nat, (i : Int) > τ.crtInstance τ.id → τ.inst ⟨τ.id, i⟩ = none) :
    SKP τ (hPropose τ alive props) := by
  unfold hPropose
  split
  · exact SKP.nil (SK.refl h)
  · unfold startPhase1
    dsimp only
    have h1 : τ.inst ⟨τ.id, (τ.crtInstance τ.id + 1).toNat⟩ = none :=
      hfr _ (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    refine ⟨SK.updateConflicts (SK.setInst ((SK.refl h).crtSet _) _ _ (fun r0 h0 _ => ?_)
      (fun ha => ?_)) _ _ _, fun o ho => DecOut.of_none ?_⟩
    · simp [h1] at h0
    · exact absurd ha (abal_pos_lt (by show ((τ.id : Nat) : Int) < nR; omega))
    · simp only [List.cons_append, List.nil_append, List.mem_cons] at ho
      rcases ho with rfl | ho
      · rfl
      · exact decOf_sendAll ho

/-! ## The system invariant -/

structure StatusInv (S : Sys C) : Prop where
  abal : ∀ p, AbalSt (S.rs p)
  dec : ∀ p e y, (p, e) ∈ S.evs → Ev.decOf e = some y → heldDec (S.rs p) y

theorem StatusInv.apply {S : Sys C} (hI : StatusInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : SKP (S.rs i) p) : StatusInv (S.apply i p.1 p.2) := by
  refine ⟨fun j => ?_, fun j e y h hy => ?_⟩
  · simp only [Sys.apply_rs, upd_apply]; split
    · exact hk.1.1
    · exact hI.abal j
  · simp only [Sys.apply_evs, List.mem_append, List.mem_filterMap] at h
    simp only [Sys.apply_rs, upd_apply]
    rcases h with h | ⟨o, ho, h⟩
    · split
      · rename_i he; subst he; exact hk.1.2 y (hI.dec j e y h hy)
      · exact hI.dec j e y h hy
    · cases o <;> simp [Out.evOf] at h
      obtain ⟨rfl, rfl⟩ := h
      split
      · exact hk.2 _ ho y hy
      · contradiction

theorem StatusInv.of_rs {S S' : Sys C} (hI : StatusInv S)
    (hrs : ∀ j, (S'.rs j).inst = (S.rs j).inst) (hevs : S'.evs = S.evs) : StatusInv S' :=
  ⟨fun j x r h => by rw [hrs j] at h; exact hI.abal j x r h,
   fun p e y h hy => by
    rw [hevs] at h
    obtain ⟨r, hr, hs⟩ := hI.dec p e y h hy
    exact ⟨r, by rw [hrs p]; exact hr, hs⟩⟩

/-- Replicas outside `0 .. n-1` never step. -/
theorem rs_high_reachable : ∀ S : Sys C, Reachable S → ∀ q, nR ≤ q → (S.rs q).crtInstance q = -1 := by
  apply reachable_induction
  · intro t q _; rfl
  · intro S S' _ hI hs q hq
    cases hs with
    | propose i _ _ hi _ _ =>
      simp only [Sys.apply_rs, upd_other _ _ _ _ (show q ≠ i by omega)]; exact hI q hq
    | deliver fr to _ _ _ hto _ =>
      simp only [Sys.apply_rs, upd_other _ _ _ _ (show q ≠ to by omega)]; exact hI q hq
    | lose => exact hI q hq
    | recover i _ _ hi _ _ =>
      simp only [Sys.apply_rs, upd_other _ _ _ _ (show q ≠ i by omega)]; exact hI q hq
    | beLeader i hi => simp only [upd_other _ _ _ _ (show q ≠ i by omega)]; exact hI q hq

theorem okName_lt {S : Sys C} (hH : ∀ q, nR ≤ q → (S.rs q).crtInstance q = -1) {x : InstId}
    (h : okName (ownerCrt S) x) : x.q < nR := by
  rcases Nat.lt_or_ge x.q nR with hc | hc
  · exact hc
  · have := hH x.q hc
    simp only [okName, ownerCrt, this] at h
    omega

theorem statusInv_step {S S' : Sys C} (hN : NamesInv S) (hB : BallotInv S)
    (hH : ∀ q, nR ≤ q → (S.rs q).crtInstance q = -1) (hI : StatusInv S) (hs : Step S S') :
    StatusInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    refine hI.apply i (hPropose_sk (hI.abal i) alive props (by rw [hN.id i]; exact hi)
      (hN.low i _) (fun n hn => ?_))
    rw [hN.id i] at hn ⊢
    cases hh : (S.rs i).inst ⟨i, n⟩ with
    | none => rfl
    | some r =>
      have := (hN.st i).1 _ r hh
      simp only [okName, ownerCrt] at this; omega
  | deliver fr to alive m rest _ hnet =>
    have hm : okName (ownerCrt S) m.inst :=
      hN.msg fr to m (hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..))
    have hI' : StatusInv { S with net := upd S.net fr (upd (S.net fr) to rest) } :=
      hI.of_rs (fun _ => rfl) rfl
    cases m
    case preAccept a => exact hI'.apply to (hPreAccept_sk (hI.abal to) a (okName_lt hH hm))
    all_goals exact hI'.apply to (hMsg_sk (hI.abal to) alive _ (fun _ h => by cases h))
  | lose fr to m rest hnet => exact hI.of_rs (fun _ => rfl) rfl
  | recover i alive x _ _ _ => exact hI.apply i (hRecover_sk (hI.abal i) alive x)
  | beLeader i _ =>
    refine hI.of_rs (fun j => ?_) rfl
    by_cases h : j = i
    · subst h; simp
    · simp [upd_other _ _ _ _ h]

theorem statusInv_init (t : Bool) : StatusInv (Sys.init (C := C) t) :=
  ⟨fun p x r h => by simp [Sys.init, RState.init] at h, fun p e y h => by simp [Sys.init] at h⟩

/-- Every reachable system satisfies the status invariant. -/
theorem statusInv_reachable : ∀ S : Sys C, Reachable S → StatusInv S :=
  reachable_induction _ statusInv_init (fun S _ hR hI hs =>
    statusInv_step (namesInv_reachable S hR) (ballotInv_reachable S hR) (rs_high_reachable S hR)
      hI hs)

/-- **`stableDecided`** (an `Inv` conjunct, Inv. 4) holds of every reachable system. -/
theorem stableDecided_reachable (S : Sys C) (h : Reachable S) : stableDecided S := by
  intro p x b v he
  have hI := statusInv_reachable S h
  rcases he with he | he
  · exact hI.dec p _ x he rfl
  · exact hI.dec p _ x he rfl

/-- **`abalDecided`** (an `Inv` conjunct, Inv. 5) holds of every reachable system. -/
theorem abalDecided_reachable (S : Sys C) (h : Reachable S) : abalDecided S :=
  fun p x r hr ha => (statusInv_reachable S h).abal p x r hr ha

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
