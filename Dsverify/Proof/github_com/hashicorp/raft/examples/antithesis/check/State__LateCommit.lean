/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.LateCommit`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LateCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__LedCommit
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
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
theorem State.LateCommit.wp_proof
    (wp_lc : State.LedCommit.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_si : setInt.spec (GF := GF) (hG := hG)) :
    State.LateCommit.spec (GF := GF) (hG := hG) := by
  intro p s np ns k c o
  wp_start as ⟨#Hs, Hns, %Hpre⟩
  obtain ⟨Hk0, Hk1, Hcfg, Hcb, Ho⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  unfold State.lateCommit at Ho
  obtain ⟨x, hx, Ho⟩ := bind_ok Ho
  wpx
  wp_apply wp_lc p s k c x $$ [Hs]
  · iframe Hs; ipureintro; exact ⟨Hk0, Hk1, Hcb, hx⟩
  wpx
  cases x
  · simp only [Bool.not_false, if_true] at Ho
    cases Ho
    wpx
    iapply HΦ; iunfold succOwn; ipureintro; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false] at Ho
    cases Ho
    ihave Hns2 := stateOwn_persist np ns $$ Hns
    imod Hns2 with #Hns2
    wpx
    wp_apply wp_clone np ns $$ [Hns2] as %q Hq
    · iexact Hns2
    wpx
    wp_apply wp_si g.CommitIndex' s.commitIndex k c $$ [HCommitIndex] as %out #Hout
    · iframe HCommitIndex; ipureintro; rw [HWf.len_commitIndex]; exact Hk1
    wpx
    have hk' : ((sint.nat k : Nat) : Int) = sint.Z k := sint_nat_cast Hk0
    wp_apply wp_set_commitIndex q ns out (setInt s.commitIndex (sint.Z k) (sint.Z c)) (by unfold setInt setAt; rw [if_neg (by omega), List.length_set, HWf.len_commitIndex, Hcfg]) $$ [Hq Hout] as Hq
    · iframe Hq Hout
    wpx
    iapply HΦ
    iunfold succOwn
    rw [hk']
    isplitr
    · ipureintro; rfl
    iexact Hq

end proof

end HraftCheck
end EtcdGrove
end Perennial
