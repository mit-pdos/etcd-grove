/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Event.resp`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__resp
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__need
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

theorem Event.resp.wp_proof (wp_need : Event.need.spec (GF := GF) (hG := hG)) :
    Event.resp.spec (GF := GF) (hG := hG) := by
  intro e ev x
  wp_start as ⟨#He, %Hx⟩
  ihave #He0 := He
  iunfold eventRO at He0
  icases He0 with ⟨%g, #Hp, %Hr, #Hl, #Hq⟩
  unfold Event.resp_ at Hx
  obtain ⟨u, hu, hx⟩ := bind_ok Hx
  cases hx
  wp_auto
  wp_apply wp_need e ev (W32 2097152) $$ [He]
  · iframe He; ipureintro; exact hu
  iStructNamed Hp
  try wp_auto
  iapply HΦ
  iunfold respPtrRO
  iexists g.Resp'
  isplitl
  · iassumption
  ipureintro; exact Hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end proof

end HraftCheck
end EtcdGrove
end Perennial
