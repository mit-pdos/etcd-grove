/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Scalar.int`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Scalar__int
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

theorem Scalar.int.wp_proof : Scalar.int.spec (GF := GF) (hG := hG) := by
  intro g v x
  wp_start as %H
  obtain ⟨⟨h1, h2, h3⟩, hx⟩ := H
  unfold Scalar.int_ at hx
  wp_auto
  cases hb : g.IsStr'
  · have hn : v.isStr = false := by rw [← h1, hb]
    rw [hn] at hx; cases hx
    wp_auto
    iapply HΦ; ipureintro; exact h3
  · exfalso
    have hn : v.isStr = true := by rw [← h1, hb]
    rw [hn] at hx; exact evalError_ne_ok _ _ hx

end proof

end HraftCheck
end EtcdGrove
end Perennial
