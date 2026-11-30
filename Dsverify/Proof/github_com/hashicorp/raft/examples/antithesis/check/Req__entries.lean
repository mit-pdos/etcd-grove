/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Req.entries`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__entries
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Req__need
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

theorem Req.entries.wp_proof (wp_need : Req.need.spec (GF := GF) (hG := hG)) :
    Req.entries.spec (GF := GF) (hG := hG) := by
  intro rp r x
  wp_start as ⟨#Hr1, %Hx⟩
  ihave #Hr0 := Hr1
  iunfold reqPtrRO at Hr0
  icases Hr0 with ⟨%g, #Hp, Hq⟩
  iunfold reqRO at Hq
  icases Hq with ⟨%Hr, #Hl⟩
  unfold Req.entries_ at Hx
  obtain ⟨u, hu, hx⟩ := bind_ok Hx
  cases hx
  wp_auto
  wp_apply wp_need rp r (W32 32) $$ [Hr1]
  · iframe Hr1; ipureintro; exact hu
  iStructNamed Hp
  try wp_auto
  iapply HΦ
  iexact Hl

end proof

end HraftCheck
end EtcdGrove
end Perennial
