/-
Lean-first (no Rocq counterpart). #68 H1 P3 (2026-11-29): the proof of `NewChecker`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewChecker
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Init0
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws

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

theorem NewChecker.wp_proof (wp_Init0 : Init0.spec (GF := GF) (hG := hG)) :
    NewChecker.spec (GF := GF) (hG := hG) := by
  intro cp cfg
  wp_start as ⟨#Hc, %Hb⟩
  iapply wp_fupd
  wp_auto
  wp_apply wp_Init0 cp cfg $$ [Hc] as %p Hp
  · iframe Hc; ipureintro; exact Hb
  try wp_auto
  imod stateOwn_persist p _ $$ Hp with #Hp
  imodintro
  iapply HΦ
  iunfold checkerOwn
  iexists _
  simp only
  iframe
  isplitr
  · iexact Hp
  isplitl
  · iunfold verdictRO
    isplitl
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    · iunfold strsRO
      iapply ownSlice_nil
  · ipureintro; exact ⟨rfl, rfl⟩

end proof

end HraftCheck
end EtcdGrove
end Perennial
