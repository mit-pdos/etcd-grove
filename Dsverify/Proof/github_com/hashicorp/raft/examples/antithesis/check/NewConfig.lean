/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `NewConfig`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.NewConfig
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetOf
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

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

theorem NewConfig.wp_proof (wp_SetOf : SetOf.spec (GF := GF) (hG := hG)) :
    NewConfig.spec (GF := GF) (hG := hG) := by
  intro sl servers nilID preVote snapshots
  wp_start as ⟨#Hs, %Hl⟩
  iapply wp_fupd
  wp_auto
  wp_apply wp_SetOf sl servers $$ [Hs] as %u #Hu
  · iframe Hs; ipureintro; exact Hl
  try wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  iunfold configRO
  unfold newConfig
  iexists _
  iframe «$r0» Hu
  ipureintro; exact ⟨rfl, rfl, rfl⟩

end proof

end HraftCheck
end EtcdGrove
end Perennial
