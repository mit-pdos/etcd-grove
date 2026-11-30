/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `cmpStr`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpStr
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

theorem cmpStr.wp_proof : cmpStr.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  unfold HraftCheck.cmpStr strLess
  by_cases h1 : go.GoStringLt a b
  · simp only [h1, decide_true]
    wp_auto
    iapply HΦ; ipureintro; rfl
  · simp only [h1, decide_false]
    wp_auto
    by_cases h2 : go.GoStringLt b a
    · simp only [h2, decide_true]
      wp_auto
      iapply HΦ; ipureintro; rfl
    · simp only [h2, decide_false]
      wp_auto
      iapply HΦ; ipureintro; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial
