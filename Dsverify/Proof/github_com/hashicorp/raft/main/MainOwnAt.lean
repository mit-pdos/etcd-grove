/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/main/MainOwnAt.lean (241f27e).
-/
/-
`mainOwnAt` is now defined in core/Defs.lean (review R1); this file keeps the lemmas
`mainOwn_unfold : mainOwn = ∃ s st F, mainOwnC s st F` and `mainOwnAt_mainOwn`, (#68 H2b, helper hk: X1, design G)
and those of the slot (`mainOwnAtG`) and the transfer flag's mirror (`mainOwnP`, `mainOwnC`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.core.Defs

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft

open proto gprot

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- (#68 H2b, helper hk: X1) `mainOwnAt` is `mainOwnAtG` at the token of some value. -/
theorem mainOwnAt_G (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊣⊢ mainOwnAtG r γ rc i s st (∃ b : Bool, rc.hk.elect.tnSt i b) := by
  unfold mainOwnAt mainOwnAtG
  exact .rfl

/-- (helper hk) The slot of `mainOwnAtG`, out, and any other back. -/
theorem mainOwnAtG_slot (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (P : IProp GF) :
    mainOwnAtG r γ rc i s st P ⊢ P ∗ (∀ Q : IProp GF, Q -∗ mainOwnAtG r γ rc i s st Q) := by
  unfold mainOwnAtG
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, %H4, H5, Hst, H7, HP, H8⟩
  iframe HP
  iintro %Q HQ
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  ipureintro; exact H4

/-- (helper hk) `mainOwnAt` at the token's value. -/
theorem mainOwnAt_tn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ∃ b : Bool, mainOwnAtG r γ rc i s st (rc.hk.elect.tnSt i b) := by
  iintro H
  ihave H := (mainOwnAt_G r γ rc i s st).1 $$ H
  icases mainOwnAtG_slot r γ rc i s st _ $$ H with ⟨⟨%b, Hb⟩, H⟩
  iexists b
  iapply H $$ Hb

theorem mainOwnAtG_tn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (b : Bool) :
    mainOwnAtG r γ rc i s st (rc.hk.elect.tnSt i b) ⊢ mainOwnAt r γ rc i s st := by
  iintro H
  icases mainOwnAtG_slot r γ rc i s st _ $$ H with ⟨Hb, H⟩
  iapply (mainOwnAt_G r γ rc i s st).2
  iapply H
  iexists b; iexact Hb

/-- (helper hk) The role's half out of `mainOwnAtG`. -/
theorem mainOwnAtG_state (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (P : IProp GF) :
    mainOwnAtG r γ rc i s st P ⊢ ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ mainOwnAtG r γ rc i s st P) := by
  unfold mainOwnAtG
  iintro ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %c, H1, H2, H3, %H4, H5, Hst, H7⟩
  iframe Hst
  iintro Hst
  iexists a, sst, cfg, ccfg, cidx, li, lch, γl, bs, c
  iframe
  ipureintro; exact H4

/-- (helper hk) `processRPC`'s post, forgetting the armed state's token value. -/
theorem mainOwnP_any (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32) (F : Bool) :
    mainOwnP r γ rc i F0 s st F ⊢ cftH rc F ∗ mainOwnAt r γ rc i s st := by
  unfold mainOwnP
  iintro ⟨HF, (⟨-, H⟩ | ⟨-, H⟩)⟩
  · iframe
  · iframe HF; iapply mainOwnAtG_tn $$ H

/-- (helper hk) Outside `Candidate`, the flag is as it was. -/
theorem mainOwnP_ne (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32) (F : Bool)
    (h : st ≠ stCandidate) :
    mainOwnP r γ rc i F0 s st F ⊢ ⌜F = F0⌝ ∗ cftH rc F ∗ mainOwnAt r γ rc i s st := by
  unfold mainOwnP
  iintro ⟨HF, (⟨%hF, H⟩ | ⟨%hF, H⟩)⟩
  · iframe; ipureintro; exact hF
  · exact absurd hF.2 h

/-- (helper hk) The flag unchanged. -/
theorem mainOwnP_same (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F : Bool) (s : SState) (st : w32) :
    cftH rc F ∗ mainOwnAt r γ rc i s st ⊢ mainOwnP r γ rc i F s st F := by
  unfold mainOwnP
  iintro ⟨HF, H⟩
  iframe HF
  ileft; iframe; ipureintro; rfl

/-- (helper hk) The flag set by a TimeoutNow, with the token at `true`. -/
theorem mainOwnP_armed (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) :
    cftH rc true ∗ mainOwnAtG r γ rc i s stCandidate (rc.hk.elect.tnSt i true) ⊢
      mainOwnP r γ rc i F0 s stCandidate true := by
  unfold mainOwnP
  iintro ⟨HF, H⟩
  iframe HF
  iright; iframe; ipureintro; exact ⟨rfl, rfl⟩

/-- (helper hk) The flag clear. -/
theorem mainOwnC_false (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    cftH rc false ∗ mainOwnAt r γ rc i s st ⊢ mainOwnC r γ rc i s st false := by
  unfold mainOwnC mainOwnP
  iintro ⟨HF, H⟩
  iframe HF
  ileft; iframe; ipureintro; rfl

/-- (helper hk) As a candidate: the token at some `b`, `true` if the flag is set. -/
theorem mainOwnC_cand (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (F : Bool) :
    mainOwnC r γ rc i s st F ⊢ cftH rc F ∗
      ∃ b : Bool, mainOwnAtG r γ rc i s st (rc.hk.elect.tnSt i b) ∗ ⌜F = true → b = true⌝ := by
  unfold mainOwnC mainOwnP
  iintro ⟨HF, (⟨%hF, H⟩ | ⟨%hF, H⟩)⟩
  · iframe HF
    icases mainOwnAt_tn r γ rc i s st $$ H with ⟨%b, H⟩
    iexists b; iframe; ipureintro; intro h; rw [hF] at h; cases h
  · iframe HF
    iexists true; iframe; ipureintro; intro _; rfl

/-- (helper hk) The role's half out of `mainOwnC`. -/
theorem mainOwnC_state (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (F : Bool) :
    mainOwnC r γ rc i s st F ⊢ ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ mainOwnC r γ rc i s st F) := by
  unfold mainOwnC mainOwnP
  iintro ⟨HF, (⟨%hF, H⟩ | ⟨%hF, H⟩)⟩
  · ihave H := (mainOwnAt_G r γ rc i s st).1 $$ H
    icases mainOwnAtG_state r γ rc i s st _ $$ H with ⟨Hst, H⟩
    iframe Hst
    iintro Hst
    iframe HF; ileft; isplitr; · ipureintro; exact hF
    iapply (mainOwnAt_G r γ rc i s st).2
    iapply H $$ Hst
  · icases mainOwnAtG_state r γ rc i s st _ $$ H with ⟨Hst, H⟩
    iframe Hst
    iintro Hst
    iframe HF; iright; isplitr; · ipureintro; exact hF
    iapply H $$ Hst

theorem mainOwn_unfold (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) :
    mainOwn r γ rc i ⊣⊢ ∃ (s : SState) (st : w32) (F : Bool), mainOwnC r γ rc i s st F ∗
      (⌜st ≠ stLeader⌝ ∨ len0Is γ s.term s.log.length ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
        pubHalf γ i s.term 0 ∗ rc.hk.elect.led i s.term) := by
  unfold mainOwn
  exact .rfl

theorem mainOwn_intro (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (st : w32) (F : Bool) : mainOwnC r γ rc i s st F ∗
      (⌜st ≠ stLeader⌝ ∨ len0Is γ s.term s.log.length ∗ ccfgOwn γ i s.term (lastCfgIdx s.log) ∗
        pubHalf γ i s.term 0 ∗ rc.hk.elect.led i s.term) ⊢
      mainOwn r γ rc i := by
  iintro H
  iapply (mainOwn_unfold r γ rc i).2
  iexists s, st, F
  iexact H

/-- Outside the state `Leader`, (#68 H2b, helper hk: X1) the flag clear. -/
theorem mainOwnAt_mainOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (st : w32) (h : st ≠ stLeader) : cftH rc false ∗ mainOwnAt r γ rc i s st ⊢ mainOwn r γ rc i := by
  iintro H
  iapply mainOwn_intro r γ rc i s st false
  isplitl [H]
  · iapply mainOwnC_false $$ H
  ileft; ipureintro; exact h

/-- (helper hk) `mainOwnC` outside the state `Leader`. -/
theorem mainOwnC_mainOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (st : w32) (F : Bool) (h : st ≠ stLeader) : mainOwnC r γ rc i s st F ⊢ mainOwn r γ rc i := by
  iintro H
  iapply mainOwn_intro r γ rc i s st F
  iframe H
  ileft; ipureintro; exact h

/-- (#68 H2b, helper hk: X1) `mainOwn`'s `mainOwnAtG` (its slot whatever the flag), and the way back. -/
theorem mainOwn_splitG (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) :
    mainOwn r γ rc i ⊢ ∃ (s : SState) (st : w32) (P : IProp GF),
      mainOwnAtG r γ rc i s st P ∗ (mainOwnAtG r γ rc i s st P -∗ mainOwn r γ rc i) := by
  iintro H
  icases (mainOwn_unfold r γ rc i).1 $$ H with ⟨%s, %st, %F, H, Hx⟩
  unfold mainOwnC mainOwnP
  icases H with ⟨HF, (⟨%hF, H⟩ | ⟨%hF, H⟩)⟩
  · ihave H := (mainOwnAt_G r γ rc i s st).1 $$ H
    iexists s, st, _
    iframe H
    iintro H
    iapply mainOwn_intro r γ rc i s st F
    iframe Hx
    unfold mainOwnC mainOwnP
    iframe HF; ileft; isplitr; · ipureintro; exact hF
    iapply (mainOwnAt_G r γ rc i s st).2 $$ H
  · iexists s, st, _
    iframe H
    iintro H
    iapply mainOwn_intro r γ rc i s st F
    iframe Hx
    unfold mainOwnC mainOwnP
    iframe HF; iright; iframe H; ipureintro; exact hF

end defs

end github_com.hashicorp.raft

end Perennial
