/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.MayStartElection`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__MayStartElection
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__PreGranted
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__IsQuorum
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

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

theorem State.MayStartElection.wp_proof (wp_PreGranted : State.PreGranted.spec (GF := GF) (hG := hG))
    (wp_IsQuorum : State.IsQuorum.spec (GF := GF) (hG := hG)) :
    State.MayStartElection.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hk⟩
  obtain ⟨Hk0, Hk1, Hsl, Hbig⟩ := Hk
  ihave #Hs' := Hs
  iunfold stateRO at Hs'
  iNamed Hs'
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hc, #Hsv, %Hb⟩
  iStructNamed Hc
  unfold State.mayStartElection
  rw [← Hb.2.1]
  wp_auto
  cases hpv : gc.PreVote'
  · try wp_auto
    simp only [Bool.not_true, Bool.false_or, Bool.true_or, Bool.not_false]
    iapply HΦ; ipureintro; trivial
  · try wp_auto
    ihave Hat := boolsRO_at g.Transfer' s.transfer k ⟨Hk0, by rw [HWf.len_transfer]; exact Hk1⟩ $$ HTransfer
    wp_apply wp_load_at _ _ _ Hk0 $$ [Hat]
    · iexact Hat
    try iintro -
    try wp_auto
    cases htr : s.transfer[sint.nat k]!
    · try wp_auto
      wp_apply wp_PreGranted p s k $$ [Hs] as %u #Hu
      · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hsl, Hbig⟩
      have hlen := preGranted_len s (sint.nat k) (by word)
      unfold Config.Bounded numBound at Hsl
      wp_apply wp_IsQuorum p s u _ $$ [Hs Hu]
      · iframe Hs Hu; ipureintro; omega
      iintro -
      wp_auto
      simp only [htr, Bool.not_true, Bool.false_or]
      iapply HΦ; ipureintro; trivial
    · try wp_auto
      simp only [htr, Bool.not_true, Bool.false_or, Bool.true_or]
      iapply HΦ; ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
