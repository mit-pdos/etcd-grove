/-
**`stateRecorded`** and **A-commitEv** (notes/epaxos-optimized-quorum-plan.md §11.2, §11.5 item 2):
a replica's instance at status ACCEPTED has its acceptance logged by the replica at `vbal` with the
instance's value, and one at COMMITTED or above its commit. Every write of a decided status logs
the event with the written value in the same atom; every other write keeps status, `vbal` and the
value, or leaves the instance undecided. The one write of the value alone, `validateHere`, meets an
undecided instance (VU, `Valid.lean`: `vm` for `hValidate`, `vc` with A-rok 5 for the coordinator).

The handlers are proved in the style of `Valid.lean` (`SameDec` on states, `SRK` with outputs).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Valid

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

/-- The events a decided record needs, as a predicate `E` on events. -/
def SRrec (E : Ev C → Prop) (x : InstId) (r : InstRec C) : Prop :=
  (r.status = stACCEPTED → E (.accepted x r.vbal (valOf r))) ∧
  (stCOMMITTED ≤ r.status → E (.committed x r.vbal (valOf r)))

/-- Every instance of `σ` is undecided, or decided in `τ` with the same status, `vbal` and value. -/
def SameDec (τ σ : RState C) : Prop :=
  ∀ x r, σ.inst x = some r → r.status < stACCEPTED ∨
    ∃ r0, τ.inst x = some r0 ∧ r0.status = r.status ∧ r0.vbal = r.vbal ∧ valOf r0 = valOf r

/-- A handler result: every instance is undecided, as in `τ`, or recorded by an output event. -/
def SRK (τ : RState C) (p : RState C × List (Out C)) : Prop :=
  ∀ x r, p.1.inst x = some r → r.status < stACCEPTED ∨
    (∃ r0, τ.inst x = some r0 ∧ r0.status = r.status ∧ r0.vbal = r.vbal ∧ valOf r0 = valOf r) ∨
    SRrec (fun e => Out.ev e ∈ p.2) x r

theorem SRrec.transport {E E' : Ev C → Prop} (hE : ∀ e, E e → E' e) {x : InstId} {r0 r : InstRec C}
    (h : SRrec E x r0) (hs : r0.status = r.status) (hv : r0.vbal = r.vbal)
    (hval : valOf r0 = valOf r) : SRrec E' x r :=
  ⟨fun h1 => by rw [← hv, ← hval]; exact hE _ (h.1 (hs ▸ h1)),
   fun h1 => by rw [← hv, ← hval]; exact hE _ (h.2 (hs ▸ h1))⟩

namespace SameDec

variable {τ σ υ : RState C}

theorem refl (σ : RState C) : SameDec σ σ := fun _ r hr => Or.inr ⟨r, hr, rfl, rfl, rfl⟩

theorem trans (h : SameDec τ σ) (h' : SameDec σ υ) : SameDec τ υ := by
  intro x r hr
  rcases h' x r hr with h1 | ⟨r1, hr1, hs1, hv1, hl1⟩
  · exact Or.inl h1
  · rcases h x r1 hr1 with h2 | ⟨r0, hr0, hs0, hv0, hl0⟩
    · exact Or.inl (hs1 ▸ h2)
    · exact Or.inr ⟨r0, hr0, hs0.trans hs1, hv0.trans hv1, hl0.trans hl1⟩

theorem of_inst (h : SameDec τ σ) {σ' : RState C} (he : σ'.inst = σ.inst) : SameDec τ σ' := by
  intro x r hr; rw [he] at hr; exact h x r hr

theorem bumpRecv (h : SameDec τ σ) (b : Int) : SameDec τ (σ.bumpRecv b) := h.of_inst (by simp)
theorem bumpCrt (h : SameDec τ σ) (q : Nat) (n : Int) : SameDec τ (σ.bumpCrt q n) :=
  h.of_inst (by simp)
theorem updateConflicts (h : SameDec τ σ) (cmds : List C) (x : InstId) (seq : Int) :
    SameDec τ (model.updateConflicts σ cmds x seq) := h.of_inst rfl
theorem waitingRecoveries (h : SameDec τ σ) (l : List InstId) :
    SameDec τ { σ with waitingRecoveries := l } := h.of_inst rfl
theorem crtSet (h : SameDec τ σ) (f : Nat → Int) : SameDec τ { σ with crtInstance := f } :=
  h.of_inst rfl

theorem setInst (h : SameDec τ σ) (x : InstId) (r : InstRec C)
    (hr : r.status < stACCEPTED ∨
      ∃ r0, τ.inst x = some r0 ∧ r0.status = r.status ∧ r0.vbal = r.vbal ∧ valOf r0 = valOf r) :
    SameDec τ (σ.setInst x r) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact hr
  · exact h y r' hy

theorem setInst_same (h : SameDec τ σ) {x : InstId} {r1 : InstRec C} (hx : σ.inst x = some r1)
    (r : InstRec C) (hs : r.status = r1.status) (hv : r.vbal = r1.vbal) (hval : valOf r = valOf r1) :
    SameDec τ (σ.setInst x r) := by
  refine h.setInst x r ?_
  rcases h x r1 hx with h1 | ⟨r0, hr0, hs0, hv0, hl0⟩
  · exact Or.inl (hs ▸ h1)
  · exact Or.inr ⟨r0, hr0, hs0.trans hs.symm, hv0.trans hv.symm, hl0.trans hval.symm⟩

theorem setInst_undec (h : SameDec τ σ) (x : InstId) (r : InstRec C) (hs : r.status < stACCEPTED) :
    SameDec τ (σ.setInst x r) := h.setInst x r (Or.inl hs)

theorem getOrDefault (h : SameDec τ σ) (x : InstId) : SameDec τ (model.getOrDefault σ x).1 := by
  unfold model.getOrDefault
  split
  · exact h
  · exact h.setInst_undec _ _ none_lt_acc

theorem modLb (h : SameDec τ σ) (x : InstId) (f : LbRec C → LbRec C) :
    SameDec τ (model.modLb σ x f) := by
  unfold model.modLb
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

theorem toSRK (h : SameDec τ σ) (os : List (Out C)) : SRK τ (σ, os) := by
  intro x r hr
  rcases h x r hr with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)

end SameDec

namespace SRK

variable {τ σ : RState C}

/-- A result followed by another, whose outputs are among the first's. -/
theorem then_ {σ1 σ2 : RState C} {os o2 : List (Out C)} (h1 : SRK τ (σ1, os)) (h2 : SRK σ1 (σ2, o2))
    (hsub : ∀ o ∈ o2, o ∈ os) : SRK τ (σ2, os) := by
  intro x r hr
  rcases h2 x r hr with h | ⟨r1, hr1, hs1, hv1, hl1⟩ | h
  · exact Or.inl h
  · rcases h1 x r1 hr1 with h | ⟨r0, hr0, hs0, hv0, hl0⟩ | h
    · exact Or.inl (hs1 ▸ h)
    · exact Or.inr (Or.inl ⟨r0, hr0, hs0.trans hs1, hv0.trans hv1, hl0.trans hl1⟩)
    · exact Or.inr (Or.inr (h.transport (fun _ h => h) hs1 hv1 hl1))
  · exact Or.inr (Or.inr (h.transport (fun e h => hsub _ h) rfl rfl rfl))

theorem mono {os os' : List (Out C)} (h : SRK τ (σ, os)) (hsub : ∀ o ∈ os, o ∈ os') :
    SRK τ (σ, os') := by
  intro x r hr
  rcases h x r hr with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.transport (fun e h => hsub _ h) rfl rfl rfl))

theorem seq {σ1 σ2 : RState C} {o1 o2 : List (Out C)} (h1 : SRK τ (σ1, o1)) (h2 : SRK σ1 (σ2, o2)) :
    SRK τ (σ2, o1 ++ o2) :=
  (h1.mono (fun _ h => List.mem_append_left _ h)).then_ h2 (fun _ h => List.mem_append_right _ h)

theorem of (h : SameDec τ σ) {p : RState C × List (Out C)} (hk : SRK σ p) : SRK τ p :=
  (h.toSRK p.2).then_ hk (fun _ h => h)

theorem post {σ' : RState C} {os : List (Out C)} (h : SRK τ (σ, os)) (h' : SameDec σ σ') :
    SRK τ (σ', os) := h.then_ (h'.toSRK []) (fun _ h => by cases h)

theorem of_inst {os : List (Out C)} (h : SRK τ (σ, os)) {σ' : RState C} (he : σ'.inst = σ.inst) :
    SRK τ (σ', os) := h.post ((SameDec.refl σ).of_inst he)

theorem write (h : SameDec τ σ) (x : InstId) (r : InstRec C) (os : List (Out C))
    (hr : SRrec (fun e => Out.ev e ∈ os) x r) : SRK τ (σ.setInst x r, os) := by
  intro y r' hy
  simp only [setInst_inst, upd_apply] at hy
  split at hy
  · rename_i hyx; subst hyx; cases hy; exact Or.inr (Or.inr hr)
  · rcases h y r' hy with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)

theorem write_u (h : SameDec τ σ) (x : InstId) (r : InstRec C) (cmds : List C) (y : InstId)
    (seq : Int) (os : List (Out C)) (hr : SRrec (fun e => Out.ev e ∈ os) x r) :
    SRK τ (model.updateConflicts (σ.setInst x r) cmds y seq, os) :=
  (write h x r os hr).of_inst rfl

theorem write_uc (h : SameDec τ σ) (x : InstId) (r : InstRec C) (q : Nat) (n : Int) (cmds : List C)
    (y : InstId) (seq : Int) (os : List (Out C)) (hr : SRrec (fun e => Out.ev e ∈ os) x r) :
    SRK τ (model.updateConflicts ((σ.setInst x r).bumpCrt q n) cmds y seq, os) :=
  (write h x r os hr).of_inst (by simp)

end SRK

theorem srrec_acc {E : Ev C → Prop} {x : InstId} {r : InstRec C} (hs : r.status = stACCEPTED)
    (he : E (.accepted x r.vbal (valOf r))) : SRrec E x r :=
  ⟨fun _ => he, fun h => absurd h (by rw [hs]; decide)⟩

theorem srrec_com {E : Ev C → Prop} {x : InstId} {r : InstRec C} (hs : r.status = stCOMMITTED)
    (he : E (.committed x r.vbal (valOf r))) : SRrec E x r :=
  ⟨fun h => absurd h (by rw [hs]; decide), fun _ => he⟩

/-! ## The building blocks -/

theorem committedHere_sd (τ : RState C) (x : InstId) : SameDec τ (committedHere τ x).1 := by
  unfold committedHere
  repeat' split
  all_goals first
    | exact SameDec.refl τ
    | skip
  rename_i r hr _ _ lb hlb _ ps _
  exact (SameDec.refl τ).setInst_same hr _ (by rfl) (by rfl) (by rfl)

theorem recoveryAccept_sr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) (fv : Bool) :
    SRK τ (recoveryAccept τ alive x cmds seq deps fv) := by
  unfold recoveryAccept
  split
  · split
    · dsimp only
      exact SRK.write_uc (SameDec.refl τ) x _ _ _ _ _ _ _ (srrec_acc (by rfl)
        (by exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))
    · exact (SameDec.refl τ).toSRK _
  · exact (SameDec.refl τ).toSRK _

theorem recoveryCommit_sr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    (cmds : List C) (seq : Int) (deps : List Int) :
    SRK τ (recoveryCommit τ alive x cmds seq deps) := by
  unfold recoveryCommit
  split
  · split
    · dsimp only
      exact (SRK.write_uc (SameDec.refl τ) x _ _ _ _ _ _ _ (srrec_com (by rfl)
        (by exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))).post
        (committedHere_sd _ x)
    · exact (SameDec.refl τ).toSRK _
  · exact (SameDec.refl τ).toSRK _

theorem endWait_sr (τ : RState C) (alive : Nat → Bool) (x : InstId)
    {p : RState C × List (Out C)} (he : endWait τ alive x = some p) : SRK τ p := by
  unfold endWait at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (injection he with he; subst he
       first | exact recoveryCommit_sr τ alive x _ _ _ | exact recoveryAccept_sr τ alive x _ _ _ _)

theorem recoveryLB_sd (τ : RState C) (x : InstId) (b : Int) : SameDec τ (recoveryLB τ x b).1 := by
  rcases hh : recoveryLB τ x b with ⟨τ', _ | lb⟩
  · rcases recoveryLB_none hh with h | ⟨r, lb, hr, hlb, h⟩
    · rw [h]; exact SameDec.refl τ
    · rw [h]; exact (SameDec.refl τ).setInst_same hr _ (by rfl) (by rfl) (by rfl)
  · rw [(recoveryLB_some hh).1]; exact SameDec.refl τ

theorem recoveryLB_sd_of {τ τ' : RState C} {x : InstId} {b : Int} {o : Option (LbRec C)}
    (hh : recoveryLB τ x b = (τ', o)) : SameDec τ τ' := by
  have := recoveryLB_sd τ x b; rw [hh] at this; exact this

theorem checkWaitingPass_sr (τ : RState C) (alive : Nat → Bool) :
    SRK τ ((checkWaitingPass τ alive).1, (checkWaitingPass τ alive).2.1) := by
  unfold checkWaitingPass
  dsimp only
  have key := foldl_inv
    (fun acc : RState C × List (Out C) × List InstId × Bool => SRK τ (acc.1, acc.2.1))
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
    τ.waitingRecoveries (τ, [], [], false) ((SameDec.refl τ).toSRK []) ?_
  · exact key.of_inst rfl
  · intro acc iid _ hacc
    rcases acc with ⟨σ1, outs, still, pr⟩
    dsimp only at hacc ⊢
    split
    · exact hacc
    · split
      · exact hacc
      · rcases hr : recoveryLB σ1 iid _ with ⟨σ2, _ | lb⟩
        · dsimp only
          exact hacc.post (recoveryLB_sd_of hr)
        · dsimp only
          have he2 := (recoveryLB_some hr).1
          subst he2
          rcases he : endWait σ2 alive iid with _ | ⟨σ3, o⟩
          · exact hacc
          · dsimp only
            exact (hacc.seq (endWait_sr σ2 alive iid he)).post ((SameDec.refl σ3).modLb iid _)

theorem checkWaitingN_sr (alive : Nat → Bool) (k : Nat) (τ : RState C) :
    SRK τ (checkWaitingN alive k τ) := by
  induction k generalizing τ with
  | zero => exact (SameDec.refl τ).toSRK []
  | succ k ih =>
    unfold checkWaitingN
    dsimp only
    split
    · exact SRK.seq (checkWaitingPass_sr τ alive) (ih _)
    · have := checkWaitingPass_sr τ alive
      simpa using this

theorem checkWaiting_sr (τ : RState C) (alive : Nat → Bool) : SRK τ (checkWaiting τ alive) :=
  checkWaitingN_sr alive _ τ

/-- `committedHere` then `checkWaiting` from `σ1`, the outputs `os` holding `checkWaiting`'s. -/
theorem commit_chain_sr {τ σ1 : RState C} {os : List (Out C)} (hS : SRK τ (σ1, os)) (x : InstId)
    (alive : Nat → Bool) (hos : ∀ o ∈ (checkWaiting (committedHere σ1 x).1 alive).2, o ∈ os) :
    SRK τ ((checkWaiting (committedHere σ1 x).1 alive).1, os) :=
  (hS.post (committedHere_sd σ1 x)).then_ (checkWaiting_sr _ alive) hos

theorem validateHere_sd (τ : RState C) (x : InstId) (b : Int) (cmds : List C)
    (seq : Int) (deps : List Int) (hu : ∀ r, τ.inst x = some r → r.status < stACCEPTED) :
    SameDec τ (validateHere τ x b cmds seq deps).1 := by
  unfold validateHere
  dsimp only
  refine (((SameDec.refl τ).getOrDefault x).setInst_undec _ _ ?_).bumpCrt _ _ |>.updateConflicts _ _ _
  show (getOrDefault τ x).2.status < stACCEPTED
  rcases getOrDefault_cases τ x with h | ⟨_, h⟩
  · exact hu _ h
  · rw [h]; exact none_lt_acc

theorem waitingK_sd {τ σ : RState C} (h : SameDec τ σ) (x : InstId) (k : Int) :
    SameDec τ (wK σ x k) := by
  unfold wK
  split
  · rename_i r hr
    split
    · exact h.setInst_same hr _ (by rfl) (by rfl) (by rfl)
    · exact h
  · exact h

/-! ## The handlers -/

theorem hPrepare_sd (τ : RState C) (m : Prepare) : SameDec τ (hPrepare τ m).1 := by
  unfold hPrepare
  dsimp only
  have h0 := ((SameDec.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · exact h0.setInst_same (Mono.getOrDefault_snd_eq _ m.x) _ (by rfl) (by rfl) (by rfl)

theorem hValidate_sd (τ : RState C) (m : Accept C)
    (hu : ∀ r, τ.inst m.x = some r → r.bal = m.ballot → r.status < stACCEPTED) :
    SameDec τ (hValidate τ m).1 := by
  unfold hValidate
  dsimp only
  have h0 := ((SameDec.refl τ).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0
  · rename_i hb
    refine h0.trans (validateHere_sd _ m.x m.ballot m.command m.seq m.deps (fun r hr => ?_))
    rw [Mono.getOrDefault_snd_eq] at hr
    cases hr
    rcases getOrDefault_cases (τ.bumpRecv m.ballot) m.x with h | ⟨_, h⟩
    · simp only [bumpRecv_inst] at h
      exact hu _ h (by simpa using hb)
    · rw [h]; exact none_lt_acc

theorem hWaiting_sr (τ : RState C) (alive : Nat → Bool) (m : Waiting) :
    SRK τ (hWaiting τ alive m) := by
  unfold hWaiting
  dsimp only
  split
  · exact (SameDec.refl τ).toSRK []
  · have h1 := (SameDec.refl τ).getOrDefault m.x
    have h2 := Mono.getOrDefault_snd_eq τ m.x
    have h3 : SameDec τ (if m.k > (getOrDefault τ m.x).2.waitingK then
        (getOrDefault τ m.x).1.setInst m.x { (getOrDefault τ m.x).2 with waitingK := m.k }
        else (getOrDefault τ m.x).1) := by
      split
      · exact h1.setInst_same h2 _ (by rfl) (by rfl) (by rfl)
      · exact h1
    exact SRK.of h3 (checkWaiting_sr _ alive)

theorem hCommit_sr (τ : RState C) (alive : Nat → Bool) (m : Accept C) :
    SRK τ (hCommit τ alive m) := by
  unfold hCommit
  dsimp only
  have h0 := (((SameDec.refl τ).bumpCrt m.x.q m.x.i).bumpRecv m.ballot).getOrDefault m.x
  split
  · exact h0.toSRK []
  · split
    · exact h0.toSRK []
    · exact commit_chain_sr (SRK.write_u h0 m.x _ _ _ _ _ (srrec_com (by rfl)
        (by exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))))
        m.x alive (fun o ho => List.mem_append_right _ ho)

theorem hAccept_sr (τ : RState C) (m : Accept C) : SRK τ (hAccept τ m) := by
  unfold hAccept
  dsimp only
  have h0 := (((SameDec.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact h0.toSRK []
  · split
    · exact h0.toSRK _
    · exact SRK.write_u h0 m.x _ _ _ _ _ (srrec_acc (by rfl) (by exact List.mem_cons_self ..))

theorem hAcceptReply_sr (τ : RState C) (alive : Nat → Bool) (m : AcceptReply) :
    SRK τ (hAcceptReply τ alive m) := by
  unfold hAcceptReply
  split
  · exact (SameDec.refl τ).toSRK []
  · rename_i r hr
    split
    · exact (SameDec.refl τ).toSRK []
    · rename_i lb hlb
      have h0 := (SameDec.refl τ).bumpRecv m.ballot
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      dsimp only
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · refine commit_chain_sr (SRK.write h0 m.x _ _ (srrec_com rfl ?_)) m.x alive
          (fun o ho => List.mem_append_right _ ho)
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_singleton_self _)))
      · exact (h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl)).toSRK []

theorem hPreAcceptReply_sr (τ : RState C) (alive : Nat → Bool) (m : PreAcceptReply) :
    SRK τ (hPreAcceptReply τ alive m) := by
  unfold hPreAcceptReply
  split
  · exact (SameDec.refl τ).toSRK []
  · rename_i r hr
    split
    · exact (SameDec.refl τ).toSRK []
    · rename_i lb hlb
      have hr' : (τ.bumpRecv m.ballot).inst m.x = some r := by simp [hr]
      have h0 := (SameDec.refl τ).bumpRecv m.ballot
      dsimp only
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · exact h0.toSRK []
      split
      · refine commit_chain_sr (SRK.write h0 m.x _ _ (srrec_com rfl ?_)) m.x alive
          (fun o ho => List.mem_append_left _ (List.mem_append_right _ ho))
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_self ..)))
      split
      · exact SRK.write h0 m.x _ _ (srrec_acc rfl (List.mem_append_left _ (List.mem_singleton_self _)))
      · exact (h0.setInst_same hr' _ (by rfl) (by rfl) (by rfl)).toSRK []

/-- `hValidateOK`'s wait (l. 67-68). -/
theorem wait_tail_sr {τ σ : RState C} (hS : SameDec τ σ) (x : InstId) (k : Int)
    (alive : Nat → Bool) (e : Ev C) :
    SRK τ ((checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).1,
      [.ev e] ++ ((List.range nR).filter (· ≠ (wK σ x k).id)).map
        (fun q => Out.send q (.waiting ⟨x, k⟩)) ++
      (checkWaiting { wK σ x k with waitingRecoveries := (wK σ x k).waitingRecoveries ++ [x] }
        alive).2) :=
  (SRK.of ((waitingK_sd hS x k).waitingRecoveries _) (checkWaiting_sr _ alive)).mono
    (fun _ ho => List.mem_append_right _ ho)

theorem hValidateOK_sr (τ : RState C) (alive : Nat → Bool) (m : ValidateOK) :
    SRK τ (hValidateOK τ alive m) := by
  unfold hValidateOK
  dsimp only
  have h0 := (SameDec.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact (h0.trans (recoveryLB_sd_of hr)).toSRK []
  · obtain ⟨he, -⟩ := recoveryLB_some hr
    subst he
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with validateOKs := lb.validateOKs ++ [m.acceptorId], inv := m.inv.foldl addInvalidating lb.inv })
    split
    · exact h0.toSRK []
    split
    · exact h0.toSRK []
    split
    · exact hm.toSRK []
    have hm2 := hm.modLb m.x (fun lb => { lb with validating := false })
    split
    · exact SRK.of hm2 (recoveryAccept_sr _ alive m.x _ _ _ _)
    split
    · exact SRK.of hm2 (recoveryAccept_sr _ alive m.x _ _ _ _)
    exact wait_tail_sr (hm2.modLb m.x (fun lb => { lb with waiting := true })) m.x _ alive _

theorem hPreAccept_sd (τ : RState C) (m : PreAccept C) : SameDec τ (hPreAccept τ m).1 := by
  unfold hPreAccept
  dsimp only
  have h0 := (((SameDec.refl τ).bumpRecv m.ballot).bumpCrt m.x.q m.x.i).getOrDefault m.x
  split
  · exact h0
  · refine (h0.setInst_undec _ _ ?_).updateConflicts _ _ _
    dsimp only; split
    · exact paeq_lt_acc
    · exact pa_lt_acc

theorem hPropose_sd (τ : RState C) (alive : Nat → Bool) (props : List (Proposal C)) :
    SameDec τ (hPropose τ alive props).1 := by
  unfold hPropose
  split
  · exact SameDec.refl τ
  · unfold startPhase1
    dsimp only
    exact SameDec.updateConflicts (SameDec.setInst_undec ((SameDec.refl τ).crtSet _) _ _ pa_lt_acc)
      _ _ _

theorem hRecover_sd (τ : RState C) (alive : Nat → Bool) (x : InstId) :
    SameDec τ (hRecover τ alive x).1 := by
  unfold hRecover
  have key : ∀ (τ0 : RState C) (r0 : InstRec C) (stop : Bool), SameDec τ τ0 →
      τ0.inst x = some r0 →
      SameDec τ (if stop = true then (τ0, ([] : List (Out C))) else
        match nextBallot τ0 r0.bal 0 with
        | none => (τ0, [])
        | some b =>
          (τ0.setInst x { r0 with bal := b, lb := some { (lbDefault : LbRec C) with
              clientProposals := r0.lb.bind (·.clientProposals), lastTriedBallot := b,
              prepareReplies := [recoverOK τ0 { r0 with bal := b } x], preparing := true } },
            [Out.ev (.selfReply (recoverOK τ0 { r0 with bal := b } x))] ++
              bcastPrepare τ0 alive x b)).1 := by
    intro τ0 r0 stop h0 hr0
    split
    · exact h0
    · split
      · exact h0
      · exact h0.setInst_same hr0 _ (by rfl) (by rfl) (by rfl)
  rcases hh : τ.inst x with _ | r0
  · exact key _ _ _ ((SameDec.refl τ).setInst_undec _ _ none_lt_acc) (by simp)
  · exact key _ _ _ (SameDec.refl τ) hh

theorem modLb_status {σ : RState C} {x : InstId} {f : LbRec C → LbRec C} {r' : InstRec C}
    (h : (model.modLb σ x f).inst x = some r') : ∃ r, σ.inst x = some r ∧ r'.status = r.status := by
  rw [modLb_inst] at h
  split at h
  · rename_i r hr
    split at h
    · simp only [upd_same, Option.some.injEq] at h; subst h; exact ⟨r, hr, rfl⟩
    · exact ⟨r', h, rfl⟩
  · exact ⟨r', h, rfl⟩

theorem recoverFromQuorum_sr (τ : RState C) (alive : Nat → Bool) (x : InstId) (lb0 : LbRec C)
    (hl : (τ.inst x).bind (·.lb) = some lb0)
    (h5 : ∀ e ∈ lb0.prepareReplies.take lb0.qSize, abal e.vballot > 0 → stACCEPTED ≤ e.status)
    (hU : (∀ e ∈ lb0.prepareReplies.take lb0.qSize, e.status < stACCEPTED) →
      ∀ r, τ.inst x = some r → r.status < stACCEPTED) :
    SRK τ (recoverFromQuorum τ alive x) := by
  unfold recoverFromQuorum
  rw [hl]
  dsimp only
  split
  · exact recoveryCommit_sr τ alive x _ _ _
  rename_i hc
  split
  · exact recoveryAccept_sr τ alive x _ _ _ _
  rename_i ha
  split
  · exact recoveryAccept_sr τ alive x _ _ _ _
  split
  · exact recoveryAccept_sr τ alive x _ _ _ _
  split
  · exact recoveryAccept_sr τ alive x _ _ _ _
  have hund := q_undecided _ h5 (fun e he hb => by
    rw [List.find?_eq_none] at hc ha
    have h1 := hc e (List.mem_filter.mpr ⟨he, by simpa [bmaxOf] using hb⟩)
    have h2 := ha e (List.mem_filter.mpr ⟨he, by simpa [bmaxOf] using hb⟩)
    simp only [decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩)
  refine SRK.then_ ((((SameDec.refl τ).modLb x _).trans (validateHere_sd _ x _ _ _ _
    (fun r hr => ?_))).toSRK _) (hValidateOK_sr _ alive _) (fun o ho => List.mem_append_right _ ho)
  obtain ⟨r0, hr0, hs⟩ := modLb_status hr
  rw [hs]; exact hU hund r0 hr0

theorem hPrepareReply_sr (τ : RState C) (alive : Nat → Bool) (m : PrepareReply C)
    (h5 : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → ∀ e ∈ lb.prepareReplies ++ [m],
      abal e.vballot > 0 → stACCEPTED ≤ e.status)
    (hvc : ∀ r lb, τ.inst m.x = some r → r.lb = some lb → lb.preparing = true →
      r.bal ≤ lb.lastTriedBallot → stACCEPTED ≤ r.status →
      ∃ e, lb.prepareReplies.head? = some e ∧ stACCEPTED ≤ e.status) :
    SRK τ (hPrepareReply τ alive m) := by
  unfold hPrepareReply
  dsimp only
  have h0 := (SameDec.refl τ).bumpRecv m.ballot
  rcases hr : recoveryLB (τ.bumpRecv m.ballot) m.x m.ballot with ⟨τ2, _ | lb⟩
  · exact (h0.trans (recoveryLB_sd_of hr)).toSRK []
  · obtain ⟨he, r, hrr, hlb, hltb, -, hbal, -⟩ := recoveryLB_some hr
    subst he
    simp only [bumpRecv_inst] at hrr
    dsimp only
    have hm := h0.modLb m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })
    split
    · exact h0.toSRK []
    split
    · exact h0.toSRK []
    split
    · exact SRK.of hm (checkWaiting_sr _ alive)
    split
    · exact hm.toSRK []
    rename_i hprep
    have hpr : lb.preparing = true := by
      cases hp : lb.preparing
      · simp [hp] at hprep
      · rfl
    have hm2 := hm.modLb m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })
    have hl2 : ((model.modLb (model.modLb (τ.bumpRecv m.ballot) m.x (fun _ => { lb with prepareReplies := lb.prepareReplies ++ [m] })) m.x (fun lb => { lb with preparing := false, qSize := lb.prepareReplies.length })).inst m.x).bind (·.lb) = some { lb with prepareReplies := lb.prepareReplies ++ [m], preparing := false, qSize := (lb.prepareReplies ++ [m]).length } := by
      simp [model.modLb, hrr, hlb]
    refine SRK.seq (SRK.of hm2 (recoverFromQuorum_sr _ alive m.x _ hl2 (by
      simp only [List.take_length]; exact h5 r lb hrr hlb) (fun hall r' hr' => ?_)))
      (checkWaiting_sr _ alive)
    obtain ⟨r1, hr1, hs1⟩ := modLb_status hr'
    obtain ⟨r2, hr2, hs2⟩ := modLb_status hr1
    simp only [bumpRecv_inst, hrr, Option.some.injEq] at hr2
    subst hr2
    rw [hs1, hs2]
    refine Nat.lt_of_not_le (fun hs => ?_)
    obtain ⟨e, he, hse⟩ := hvc r lb hrr hlb hpr hbal hs
    have := hall e (by simp only [List.take_length]
                       exact List.mem_append_left _ (List.mem_of_mem_head? he))
    omega

/-! ## The system invariant -/

/-- **`stateRecorded`**, per replica and with the replica's own events: an instance at status
ACCEPTED has its acceptance at `vbal` with its value logged by its replica, one at COMMITTED or above
its commit. -/
def SRInv (S : Sys C) : Prop :=
  ∀ p x r, (S.rs p).inst x = some r → SRrec (fun e => (p, e) ∈ S.evs) x r

theorem SRInv.apply {S : Sys C} (hI : SRInv S) (i : Nat) {p : RState C × List (Out C)}
    (hk : SRK (S.rs i) p) : SRInv (S.apply i p.1 p.2) := by
  intro j x r hr
  rw [apply_rs_eq] at hr
  have hev : ∀ q e, (q, e) ∈ S.evs → (q, e) ∈ (S.apply i p.1 p.2).evs :=
    fun q e h => mem_apply_evs.mpr (Or.inl h)
  split at hr
  · rename_i hji; subst hji
    rcases hk x r hr with h | ⟨r0, hr0, hs0, hv0, hl0⟩ | h
    · exact ⟨fun h1 => absurd h (by rw [h1]; omega), fun h1 => absurd h (by
        simp only [stCOMMITTED, stACCEPTED] at h1 ⊢; omega)⟩
    · exact (hI _ x r0 hr0).transport (fun e h => hev _ e h) hs0 hv0 hl0
    · exact h.transport (fun e h => mem_apply_evs.mpr (Or.inr ⟨rfl, h⟩)) rfl rfl rfl
  · exact (hI j x r hr).transport (fun e h => hev _ e h) rfl rfl rfl

theorem srInv_step {S S' : Sys C} (hB : BallotInv S) (hR : RepInv S) (hV : VInv S) (hI : SRInv S)
    (hs : Step S S') : SRInv S' := by
  cases hs with
  | propose i alive props hi _ _ =>
    exact hI.apply i ((hPropose_sd (S.rs i) alive props).toSRK _)
  | deliver fr to alive m rest _ hnet =>
    have hmem : (fr, to, m) ∈ S.sent := hB.net fr to m (by rw [hnet]; exact List.mem_cons_self ..)
    have hI0 : SRInv ({ S with net := upd S.net fr (upd (S.net fr) to rest) } : Sys C) := hI
    refine hI0.apply to ?_
    show SRK (S.rs to) (hMsg (S.rs to) alive m)
    cases m with
    | prepare pm => exact (hPrepare_sd (S.rs to) pm).toSRK _
    | prepareReply pm =>
      refine hPrepareReply_sr (S.rs to) alive pm (fun r lb hr hl e he => ?_)
        (fun r lb hr hl hp hb hs => hV.vc to pm.x r lb hr hl hp hb hs)
      rcases List.mem_append.mp he with he | he
      · obtain ⟨-, -, hprov⟩ := (hR.st to pm.x r lb hr hl).1 e he
        rcases hprov with ⟨-, hev⟩ | hs
        · exact hV.rok5 e (Or.inr ⟨to, hev⟩)
        · exact hV.rok5 e (Or.inl ⟨_, _, hs⟩)
      · simp only [List.mem_singleton] at he; subst he
        exact hV.rok5 _ (Or.inl ⟨fr, to, hmem⟩)
    | preAccept pm => exact (hPreAccept_sd (S.rs to) pm).toSRK _
    | preAcceptReply pm => exact hPreAcceptReply_sr (S.rs to) alive pm
    | accept am => exact hAccept_sr (S.rs to) am
    | acceptReply am => exact hAcceptReply_sr (S.rs to) alive am
    | commit am => exact hCommit_sr (S.rs to) alive am
    | validate am =>
      exact (hValidate_sd (S.rs to) am (fun r hr hb =>
        hV.vm fr to am r (by rw [hnet]; exact List.mem_cons_self ..) hr hb)).toSRK _
    | validateOK vm => exact hValidateOK_sr (S.rs to) alive vm
    | waiting w => exact hWaiting_sr (S.rs to) alive w
  | lose fr to m rest hnet => exact hI
  | recover i alive x hi _ _ =>
    exact hI.apply i ((hRecover_sd (S.rs i) alive x).toSRK _)
  | beLeader i _ =>
    intro j x r hr
    by_cases h : j = i
    · subst h; simp at hr; exact hI j x r hr
    · simp [upd_other _ _ _ _ h] at hr; exact hI j x r hr

theorem srInv_init (t : Bool) : SRInv (Sys.init (C := C) t) :=
  fun p x r h => by simp [Sys.init, RState.init] at h

theorem srInv_reachable : ∀ S : Sys C, Reachable S → SRInv S :=
  reachable_induction _ srInv_init (fun S _ hR hI hs =>
    srInv_step (ballotInv_reachable S hR) (repInv_reachable S hR) (vInv_reachable S hR) hI hs)

/-- **`stateRecorded`** (an `Inv` conjunct) holds of every reachable system. -/
theorem stateRecorded_reachable (S : Sys C) (hR : Reachable S) : stateRecorded S := by
  intro p x r hr
  have h := srInv_reachable S hR p x r hr
  exact ⟨fun hs => Or.inr ⟨p, h.1 hs⟩, fun hs => Or.inr ⟨p, h.2 hs⟩⟩

/-- **A-commitEv** (plan §11.2): a replica holding an instance at COMMITTED or above logged its
commit, at `vbal`, with the instance's value; and at ACCEPTED, its acceptance. -/
theorem commitEv_reachable (S : Sys C) (hR : Reachable S) :
    ∀ p x r, (S.rs p).inst x = some r →
      (r.status = stACCEPTED → evAt S p (.accepted x r.vbal (valOf r))) ∧
      (stCOMMITTED ≤ r.status → evAt S p (.committed x r.vbal (valOf r))) :=
  srInv_reachable S hR

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
