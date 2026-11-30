/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Resp.success`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__success
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Resp__need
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

theorem Resp.success.wp_proof (wp_need : Resp.need.spec (GF := GF) (hG := hG)) :
    Resp.success.spec (GF := GF) (hG := hG) := by
  intro rp r x
  wp_start as ⟨#Hr1, %Hx⟩
  ihave #Hr0 := Hr1
  iunfold respPtrRO at Hr0
  icases Hr0 with ⟨%g, #Hp, %Hr⟩
  unfold Resp.success_ at Hx
  obtain ⟨u, hu, hx⟩ := bind_ok Hx
  cases hx
  wp_auto
  wp_apply wp_need rp r (W32 2) $$ [Hr1]
  · iframe Hr1; ipureintro; exact hu
  iStructNamed Hp
  try wp_auto
  rw [Hr.2.2.2.1]
  iapply HΦ
  ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
