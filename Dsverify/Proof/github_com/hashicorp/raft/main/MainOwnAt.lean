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

/-- (#68 H2b, helper hk: X1) `mainOwnAt` is `mainOwnAtG` at the tokens of some values. -/
theorem mainOwnAt_G (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊣⊢ mainOwnAtG r γ rc i s st (mslot rc.hk i st) := by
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

/-- (#68 H2b, helper hr: O5) `mainOwnAt` at the tokens' values. -/
theorem mainOwnAt_V (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    mainOwnAt r γ rc i s st ⊢ ∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s st b o := by
  iintro H
  ihave H := (mainOwnAt_G r γ rc i s st).1 $$ H
  icases mainOwnAtG_slot r γ rc i s st _ $$ H with ⟨Hsl, H⟩
  iunfold mslot at Hsl
  icases Hsl with ⟨%b, %o, Hb⟩
  iexists b, o
  iapply H $$ Hb

/-- (helper hr) `mainOwnAtV` forgets the values. -/
theorem mainOwnAtV_at (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) :
    mainOwnAtV r γ rc i s st b o ⊢ mainOwnAt r γ rc i s st := by
  iintro H
  icases mainOwnAtG_slot r γ rc i s st _ $$ H with ⟨Hb, H⟩
  iapply (mainOwnAt_G r γ rc i s st).2
  iapply H
  iunfold mslot
  iexists b, o; iexact Hb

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

/-- (helper hk) `processRPC`'s post (as `mainOwnP`), forgetting the tokens' values. -/
theorem mainOwnP_any (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32) (F : Bool) :
    mainOwnP r γ rc i F0 s st F ⊢ cftH rc F ∗ mainOwnAt r γ rc i s st := by
  unfold mainOwnP
  iintro ⟨HF, %b, %o, H, -, -⟩
  iframe HF; iapply mainOwnAtV_at $$ H

/-- (helper hk) Outside `Candidate`, the flag is as it was. -/
theorem mainOwnP_ne (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32) (F : Bool)
    (h : st ≠ stCandidate) :
    mainOwnP r γ rc i F0 s st F ⊢ ⌜F = F0⌝ ∗ cftH rc F ∗ mainOwnAt r γ rc i s st := by
  unfold mainOwnP
  iintro ⟨HF, %b, %o, H, -, %hF⟩
  iframe HF
  isplitr
  · ipureintro; rcases hF with hF | hF
    · exact hF
    · exact absurd hF.2.1 h
  iapply mainOwnAtV_at $$ H

/-- (helper hr) The flag clear, at the values. -/
theorem mainOwnP_falseV (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) (st : w32)
    (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (h : F0 = false) :
    cftH rc false ∗ mainOwnAtV r γ rc i s st b o ⊢ mainOwnP r γ rc i F0 s st false := by
  unfold mainOwnP
  iintro ⟨HF, H⟩
  iframe HF
  iexists b, o; iframe H; ipureintro; exact ⟨fun h' => (by cases h'), Or.inl h.symm⟩

/-- (helper hk) The flag set by a TimeoutNow, with the token at `true` and (helper hr) the epoch closed. -/
theorem mainOwnP_armed (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F0 : Bool) (s : SState) :
    cftH rc true ∗ mainOwnAtV r γ rc i s stCandidate true none ⊢
      mainOwnP r γ rc i F0 s stCandidate true := by
  unfold mainOwnP
  iintro ⟨HF, H⟩
  iframe HF
  iexists true, none; iframe H; ipureintro; exact ⟨fun _ => rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- (helper hr: O5) `processRPC`'s relational post gives its old one (`mainOwnP`). -/
theorem mainOwnR_P (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F : Bool) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) (s' : SState) (st' : w32) (F' : Bool) :
    mainOwnR r γ rc i F st b o s' st' F' ⊢ mainOwnP r γ rc i F s' st' F' := by
  unfold mainOwnR mainOwnP
  iintro ⟨HF, %b', %o', H, %hF, %hc⟩
  iframe HF
  iexists b', o'; iframe H
  ipureintro
  refine ⟨hF, ?_⟩
  rcases hc with ⟨h, -⟩ | ⟨h1, h2, h3⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3⟩
  · exact Or.inl h

/-- (helper hr: O5) A handler's relational post (the role and the tokens kept, or stepped down) as `processRPC`'s. -/
theorem mainOwnR_handler (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F : Bool) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) (s' : SState) (st' : w32) (b' : Bool) (o' : Option (Nat × Nat × Nat × Nat))
    (hF : F = true → o = none) (h : (st' = st ∧ b' = b ∧ o' = o) ∨ (st' = stFollower ∧ o' = none)) :
    cftH rc F ∗ mainOwnAtV r γ rc i s' st' b' o' ⊢ mainOwnR r γ rc i F st b o s' st' F := by
  unfold mainOwnR
  iintro ⟨HF, H⟩
  iframe HF
  iexists b', o'; iframe H
  ipureintro
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact ⟨fun hf => h3 ▸ hF hf, Or.inl ⟨rfl, h1, h2, h3⟩⟩
  · exact ⟨fun _ => h2, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩

/-- (helper hr: O5) A TimeoutNow's post as `processRPC`'s. -/
theorem mainOwnR_armed (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (F : Bool) (st : w32) (b : Bool)
    (o : Option (Nat × Nat × Nat × Nat)) (s : SState) :
    cftH rc true ∗ mainOwnAtV r γ rc i s stCandidate true none ⊢ mainOwnR r γ rc i F st b o s stCandidate true := by
  unfold mainOwnR
  iintro ⟨HF, H⟩
  iframe HF
  iexists true, none; iframe H
  ipureintro; exact ⟨fun _ => rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- (helper hk) The flag clear. -/
theorem mainOwnC_false (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) :
    cftH rc false ∗ mainOwnAt r γ rc i s st ⊢ mainOwnC r γ rc i s st false := by
  iintro ⟨HF, H⟩
  icases mainOwnAt_V r γ rc i s st $$ H with ⟨%b, %o, H⟩
  iapply mainOwnP_falseV r γ rc i false s st b o rfl $$ [$HF $H]

/-- (helper hk) As a candidate: the tokens at some `b`, `o`, the TimeoutNow token `true` and (helper hr) the epoch
closed if the flag is set. -/
theorem mainOwnC_cand (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (F : Bool) :
    mainOwnC r γ rc i s st F ⊢ cftH rc F ∗
      ∃ (b : Bool) (o : Option (Nat × Nat × Nat × Nat)), mainOwnAtV r γ rc i s st b o ∗
        ⌜F = true → b = true ∧ o = none⌝ := by
  unfold mainOwnC mainOwnP
  iintro ⟨HF, %b, %o, H, %ho, %hF⟩
  iframe HF
  iexists b, o; iframe H
  ipureintro; intro h
  rcases hF with hF | hF
  · rw [hF] at h; cases h
  · exact ⟨hF.2.2, ho h⟩

/-- (helper hk) The role's half out of `mainOwnC`. -/
theorem mainOwnC_state (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (st : w32) (F : Bool) :
    mainOwnC r γ rc i s st F ⊢ ghostVar rc.dur.role (1 : Qp).half st ∗
      (ghostVar rc.dur.role (1 : Qp).half st -∗ mainOwnC r γ rc i s st F) := by
  unfold mainOwnC mainOwnP
  iintro ⟨HF, %b, %o, H, %h1, %h2⟩
  icases mainOwnAtG_state r γ rc i s st _ $$ H with ⟨Hst, H⟩
  iframe Hst
  iintro Hst
  iframe HF; iexists b, o
  isplitl [H Hst]; · iapply H $$ Hst
  ipureintro; exact ⟨h1, h2⟩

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

/-- (helper hr) `mainOwnAt_mainOwn` at the tokens' values. -/
theorem mainOwnAtV_mainOwn (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState)
    (st : w32) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)) (h : st ≠ stLeader) :
    cftH rc false ∗ mainOwnAtV r γ rc i s st b o ⊢ mainOwn r γ rc i := by
  iintro H
  iapply mainOwn_intro r γ rc i s st false
  isplitl [H]
  · iapply mainOwnP_falseV r γ rc i false s st b o rfl $$ H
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
  icases H with ⟨HF, %b, %o, H, %h1, %h2⟩
  iexists s, st, _
  iframe H
  iintro H
  iapply mainOwn_intro r γ rc i s st F
  iframe Hx
  unfold mainOwnC mainOwnP
  iframe HF; iexists b, o; iframe H; ipureintro; exact ⟨h1, h2⟩

end defs

end github_com.hashicorp.raft

end Perennial
