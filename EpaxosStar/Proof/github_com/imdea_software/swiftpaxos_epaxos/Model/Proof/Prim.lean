/-
The state primitives' effect on each field (`setInst`, `bumpRecv`, `bumpCrt`, `updateConflicts`,
`getOrDefault`, `modLb`), and `recoveryLB`'s two outcomes: the vocabulary the handler proofs of M2
(notes/epaxos-optimized-quorum-plan.md §11) rewrite with.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Proof.Mono

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model

variable {C : Type} [DecidableEq C] [EpCmd C] [EpN]

section
variable (σ : RState C) (x : InstId) (r : InstRec C) (b : Int) (q : Nat) (n : Int)
  (cmds : List C) (seq : Int)

@[simp] theorem setInst_inst : (σ.setInst x r).inst = upd σ.inst x (some r) := rfl
@[simp] theorem setInst_id : (σ.setInst x r).id = σ.id := rfl
@[simp] theorem setInst_crt : (σ.setInst x r).crtInstance = σ.crtInstance := rfl
@[simp] theorem setInst_waitingRecoveries :
    (σ.setInst x r).waitingRecoveries = σ.waitingRecoveries := rfl

@[simp] theorem bumpRecv_inst : (σ.bumpRecv b).inst = σ.inst := by
  unfold RState.bumpRecv; split <;> rfl
@[simp] theorem bumpRecv_id : (σ.bumpRecv b).id = σ.id := by
  unfold RState.bumpRecv; split <;> rfl
@[simp] theorem bumpRecv_crt : (σ.bumpRecv b).crtInstance = σ.crtInstance := by
  unfold RState.bumpRecv; split <;> rfl
@[simp] theorem bumpRecv_waitingRecoveries :
    (σ.bumpRecv b).waitingRecoveries = σ.waitingRecoveries := by
  unfold RState.bumpRecv; split <;> rfl

@[simp] theorem bumpCrt_inst : (σ.bumpCrt q n).inst = σ.inst := by
  unfold RState.bumpCrt; split <;> rfl
@[simp] theorem bumpCrt_id : (σ.bumpCrt q n).id = σ.id := by
  unfold RState.bumpCrt; split <;> rfl
@[simp] theorem bumpCrt_waitingRecoveries :
    (σ.bumpCrt q n).waitingRecoveries = σ.waitingRecoveries := by
  unfold RState.bumpCrt; split <;> rfl

@[simp] theorem updateConflicts_inst : (updateConflicts σ cmds x seq).inst = σ.inst := rfl
@[simp] theorem updateConflicts_id : (updateConflicts σ cmds x seq).id = σ.id := rfl
@[simp] theorem updateConflicts_crt :
    (updateConflicts σ cmds x seq).crtInstance = σ.crtInstance := rfl
@[simp] theorem updateConflicts_waitingRecoveries :
    (updateConflicts σ cmds x seq).waitingRecoveries = σ.waitingRecoveries := rfl

end

/-- `getOrDefault` adds the default instance where there was none. -/
theorem getOrDefault_inst (σ : RState C) (x : InstId) :
    (getOrDefault σ x).1.inst =
      match σ.inst x with
      | some _ => σ.inst
      | none => upd σ.inst x (some newInstanceDefault) := by
  unfold getOrDefault; split <;> simp_all

theorem getOrDefault_id (σ : RState C) (x : InstId) : (getOrDefault σ x).1.id = σ.id := by
  unfold getOrDefault; split <;> rfl

/-- `modLb` replaces `x`'s bookkeeping `lb` by `f lb`. -/
theorem modLb_inst (σ : RState C) (x : InstId) (f : LbRec C → LbRec C) :
    (modLb σ x f).inst =
      match σ.inst x with
      | some r => match r.lb with
        | some lb => upd σ.inst x (some { r with lb := some (f lb) })
        | none => σ.inst
      | none => σ.inst := by
  unfold modLb; repeat' split
  all_goals simp_all

/-- `recoveryLB` returns the live bookkeeping, the state unchanged. -/
theorem recoveryLB_some {σ σ' : RState C} {x : InstId} {b : Int} {lb : LbRec C}
    (h : recoveryLB σ x b = (σ', some lb)) :
    σ' = σ ∧ ∃ r, σ.inst x = some r ∧ r.lb = some lb ∧ lb.lastTriedBallot = b ∧
      isInitialBallot b x = false ∧ r.bal ≤ lb.lastTriedBallot ∧ r.status < stCOMMITTED := by
  unfold recoveryLB at h
  repeat' split at h
  all_goals (try simp only [Prod.mk.injEq, reduceCtorEq, and_false, Option.some.injEq] at h)
  rename_i _ r hr _ lb' hlb h1 h2
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, r, hr, hlb, ?_⟩
  simp only [not_or, Bool.not_eq_true] at h1 h2
  refine ⟨by omega, h1.2, by omega, by omega⟩

/-- `recoveryLB` that returns nothing leaves the instance's record but for the flags. -/
theorem recoveryLB_none {σ σ' : RState C} {x : InstId} {b : Int}
    (h : recoveryLB σ x b = (σ', none)) :
    σ' = σ ∨ ∃ r lb, σ.inst x = some r ∧ r.lb = some lb ∧
      σ' = σ.setInst x { r with lb := some { lb with preparing := false, validating := false,
                                                       waiting := false } } := by
  unfold recoveryLB at h
  repeat' split at h
  all_goals (try simp only [Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h)
  all_goals first
    | exact Or.inl h.symm
    | (rename_i _ r hr _ lb hlb _ _; exact Or.inr ⟨r, lb, hr, hlb, h.symm⟩)

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
