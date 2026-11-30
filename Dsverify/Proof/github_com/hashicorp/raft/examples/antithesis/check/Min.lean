/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29), ported from etcd's checker proof: the proof of `Min`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Min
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

theorem Min.wp_proof : Min.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro; unfold imin; rw [ite_eq_left (by word)]
  · iapply HΦ; ipureintro; unfold imin; rw [ite_eq_right (by word)]

end proof

end HraftCheck
end EtcdGrove
end Perennial
