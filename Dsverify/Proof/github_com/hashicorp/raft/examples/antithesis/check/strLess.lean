/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29), ported from etcd's checker proof: the proof of `strLess`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.strLess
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

theorem strLess.wp_proof : strLess.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  unfold strLess
  iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
