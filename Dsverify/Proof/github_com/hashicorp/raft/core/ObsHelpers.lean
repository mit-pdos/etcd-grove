/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/core/ObsHelpers.lean (241f27e).
-/
/-
Helper lemmas for the observer proofs (agent CORE, group C): an observation that is not the
`RaftState` `Leader` value (Q4 of notes/raft-iface-lean.md).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Laws
public import Perennial.Golang.Theory.Map

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft

open proto gprot

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A value of a named type other than `RaftState` is not `leaderObs`. -/
theorem mkOk_ne_leaderObs (t : go.GoType) (v : val) (h : t ≠ RaftState.ty) :
    interface.mkOk t v ≠ leaderObs := by
  unfold leaderObs
  simp only [Ne, interface.mkOk]
  intro h'
  simp_all

/-- A value of another named type is never a `RaftState` interface value. -/
theorem mkOk_not_raftState (t : go.GoType) (x : val) (h : t ≠ RaftState.ty) :
    ∀ v, interface.mkOk t x = interface.mkOk RaftState.ty v →
      ∃ st : w32, v = #st ∧ (st = stFollower ∨ st = stCandidate) := by
  intro v hv
  simp only [interface.mkOk] at hv
  simp_all

theorem leaderObservation_ty_ne : LeaderObservation.ty ≠ RaftState.ty := by
  unfold LeaderObservation.ty RaftState.ty; simp

/-- (#68 H2 R6) An observation of another named type than `RaftState` carries no role. -/
theorem obsRole_other (rc : RCtx GF) (i : SID) (st0 : w32) (b : Bool) (t : go.GoType) (x : val) (h : t ≠ RaftState.ty)
    (T : Nat) : ⊢ obsRole (GF := GF) rc i st0 b (interface.mkOk t x) T := by
  unfold obsRole
  ileft; ipureintro
  intro v hv
  simp only [interface.mkOk] at hv
  simp_all

/-- (#68 H2b, helper rw) **A `RaftState` observation is of a role** (`obsArg`: `Follower`, `Candidate` or, the
election's, `Leader`; never `Shutdown`), for the client's observer. -/
theorem obsArg_role {hk : RaftHooks GF} (γ : GNames) (i : SID) (s : SState) (st : w32) :
    obsArg (GF := GF) γ hk i s (interface.mkOk RaftState.ty #st) ⊢
      ⌜st = stFollower ∨ st = stCandidate ∨ st = stLeader⌝ := by
  by_cases hl : st = stLeader
  · iintro -; ipureintro; exact Or.inr (Or.inr hl)
  have hne : interface.mkOk RaftState.ty #st ≠ leaderObs := by
    unfold leaderObs; rw [Ne, interface_mkOk_inj]; rintro ⟨-, hv⟩; exact hl (go.IntoValInj.intoVal_inj hv)
  unfold obsArg
  rw [if_neg hne]
  iintro %h
  obtain ⟨st', hv, hst⟩ := h #st rfl
  have e : st = st' := go.IntoValInj.intoVal_inj hv
  subst e
  ipureintro
  rcases hst with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

variable [package_sem : github_com.hashicorp.raft.Assumptions] in
include sem package_sem in
/-- (#68 H2 R6) `obsArg` and `obsRole` of an observation of another named type than `RaftState`. -/
theorem obsArgRole_other {hk : RaftHooks GF} (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st0 : w32) (b : Bool)
    (t : go.GoType) (x : val) (h : t ≠ RaftState.ty) (T : Nat := s.term) :
    ⊢ obsArg (GF := GF) γ hk i s (interface.mkOk t x) ∗ obsRole rc i st0 b (interface.mkOk t x) T := by
  isplitl
  · iapply obsArg_other γ i s _ (mkOk_ne_leaderObs _ _ h) (mkOk_not_raftState _ _ h)
  · iapply obsRole_other rc i st0 b t x h T

end

end github_com.hashicorp.raft

end Perennial
