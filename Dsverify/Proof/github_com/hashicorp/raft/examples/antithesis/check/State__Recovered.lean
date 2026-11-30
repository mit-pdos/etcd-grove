/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.Recovered`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Recovered
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.recoveredHead
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__recoveredTail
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

theorem State.Recovered.wp_proof (wp_recoveredHead : recoveredHead.spec (GF := GF) (hG := hG))
    (wp_recoveredTail : State.recoveredTail.spec (GF := GF) (hG := hG)) :
    State.Recovered.spec (GF := GF) (hG := hG) := by
  intro p s k e ev t vt vf ll l snl sn b r
  wp_start as ⟨#Hs, #He, #Hl, #Hsn, %Hr⟩
  obtain ⟨hk0, hk1, hb, hbig, hr⟩ := Hr
  unfold State.recovered at hr
  cases h1 : recoveredHead ev (sint.Z t) (sint.Z vt) vf sn with
  | error _ => rw [h1] at hr; cases hr
  | ok x1 =>
  wp_auto
  wp_apply wp_recoveredHead e ev t vt vf snl sn x1 $$ [He Hsn]
  · iframe He Hsn; ipureintro; exact h1
  cases x1
  · rw [h1, andM_ok_false] at hr; cases hr
    try wp_auto
    iapply HΦ; iempintro
  · rw [h1, andM_ok_true] at hr
    try wp_auto
    wp_apply wp_recoveredTail p s k e ev ll l snl sn b r $$ [Hs He Hl Hsn]
    · iframe Hs He Hl Hsn; ipureintro; exact ⟨hk0, hk1, hb, hbig, hr⟩
    try wp_auto
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
