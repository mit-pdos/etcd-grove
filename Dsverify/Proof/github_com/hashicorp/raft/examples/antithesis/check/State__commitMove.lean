/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.commitMove`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__commitMove
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__moved
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__commit
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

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

set_option goose.wp.extras false in
theorem State.commitMove.wp_proof
    (wp_mv : State.moved.spec (GF := GF) (hG := hG))
    (wp_lc : State.LateCommit.spec (GF := GF) (hG := hG))
    (wp_commit : Event.commit.spec (GF := GF) (hG := hG)) :
    State.commitMove.spec (GF := GF) (hG := hG) := by
  intro p s np ns k e ev o
  wp_start as ⟨#Hs, Hns, #He, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcfg, Hcb, Ho⟩ := Hpre
  unfold State.commitMove at Ho
  obtain ⟨x, hx, Ho⟩ := bind_ok Ho
  wpx
  wp_apply wp_mv p s k e ev x $$ [Hs He]
  · iframe Hs He; ipureintro; exact ⟨Hk0, Hk1, hx⟩
  wpx
  cases x
  · simp only [Bool.false_eq_true, if_false] at Ho
    cases Ho
    wpx
    iapply HΦ
    iunfold succOwn
    isplitr
    · ipureintro; rfl
    iexact Hns
  · simp only [if_true] at Ho
    obtain ⟨c, hc, Ho⟩ := bind_ok Ho
    wpx
    wp_apply wp_commit e ev c $$ [He] as %wc %Hwc
    · iframe He; ipureintro; exact hc
    wpx
    wp_apply wp_lc p s np ns k wc o $$ [Hs Hns] as %q %ok Hq
    · iframe Hs Hns; ipureintro; exact ⟨Hk0, Hk1, Hcfg, Hcb, by rw [Hwc]; exact Ho⟩
    wpx
    iapply HΦ; iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
