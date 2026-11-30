/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `factsAdd`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsAdd
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.factsHas
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.OpsLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

theorem factsAdd.wp_proof (wp_factsHas : factsHas.spec (GF := GF) (hG := hG)) :
    factsAdd.spec (GF := GF) (hG := hG) := by
  intro sl fs g f
  wp_start as ⟨#Hs, #Hf, %Hb⟩
  ihave #Hs0 := Hs
  iunfold factsRO at Hs0
  icases Hs0 with ⟨%gs, #Hgs, #Hrel⟩
  ihave %Hlen := ownSlice_len $$ Hgs
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hrel
  iapply wp_fupd
  wp_auto
  wp_apply wp_factsHas sl fs g f $$ [Hs Hf]
  · iframe Hs Hf
  unfold HraftCheck.factsAdd
  cases hc : factsHas fs f
  · try wp_auto
    wp_apply (wp_slice_make3 (V := G.Fact) (W64 0) (sl.len + W64 1) ⟨by word, by word⟩) as %o ⟨Ho, Hocap, -⟩
    try wp_auto
    wp_apply wp_slice_append o _ sl gs DFrac.discard $$ [Ho Hocap Hgs] as %o1 ⟨Ho1, Hocap1, -⟩
    · iframe Ho Hocap; iexact Hgs
    try wp_auto
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [Ho1 Hocap1 Hsl1] as %o2 ⟨Ho2, -, -⟩
    · iframe
    try wp_auto
    imod ownSlice_persist $$ Ho2 with #Ho2
    imodintro
    iapply HΦ
    iunfold factsRO
    iexists _
    iframe Ho2
    simp only [Bool.false_eq_true, ↓reduceIte, List.replicate, List.nil_append]
    iapply (BigSepL2.bigSepL2_app_wand (Φ := fun _ g x => factRO (GF := GF) g x)) $$ Hrel
    iapply (BigSepL2.bigSepL2_singleton (Φ := fun _ g x => factRO (GF := GF) g x)).2
    iframe Hf
  · try wp_auto
    imodintro
    iapply HΦ
    simp only [↓reduceIte]
    iexact Hs

end proof

end HraftCheck
end EtcdGrove
end Perennial
