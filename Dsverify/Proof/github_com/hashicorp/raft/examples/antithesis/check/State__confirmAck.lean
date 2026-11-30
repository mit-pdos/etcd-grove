/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `State.confirmAck`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__confirmAck
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Max
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setConfirmed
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
theorem State.confirmAck.wp_proof
    (wp_max : Max.spec (GF := GF) (hG := hG))
    (wp_set : setConfirmed.spec (GF := GF) (hG := hG)) :
    State.confirmAck.spec (GF := GF) (hG := hG) := by
  intro p s k t last
  wp_start as ⟨#Hs, %Hpre⟩
  obtain ⟨Hk0, Hk1⟩ := Hpre
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  have hkc : 0 ≤ sint.Z k ∧ sint.Z k < s.confirmed.length := by rw [HWf.len_confirmed]; exact ⟨Hk0, Hk1⟩
  icases confirmedsRO_at _ _ k hkc $$ HConfirmed with ⟨%cv, #Hcv, %Hcr⟩
  wpx
  icases sliceAt_elem _ k cv Hk0 $$ Hcv with ⟨%Hlt, #He⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z g.Confirmed'.len from ⟨Hk0, Hlt⟩))]
  icases typedPointsto_split _ _ _ $$ He with Hef
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Hef
  wpx
  have hk' : ((sint.nat k : Nat) : Int) = sint.Z k := sint_nat_cast Hk0
  unfold State.confirmAck
  rw [hk']
  wp_if_destruct
  · wpx
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z k ∧ sint.Z k < sint.Z g.Confirmed'.len from ⟨Hk0, Hlt⟩))]
    wpx
    wp_apply wp_max cv.Index' last as %w %Hw
    wpx
    wp_apply wp_set g.Confirmed' s.confirmed k _ { term := sint.Z cv.Term', index := sint.Z w } $$ [HConfirmed] as %out #Hout
    · iframe HConfirmed; ipureintro; exact ⟨⟨rfl, rfl⟩, by rw [HWf.len_confirmed]; exact Hk1⟩
    wpx
    iapply HΦ
    have ht : (s.confirmed[sint.nat k]!).term = sint.Z cv.Term' := Hcr.1.symm
    rw [if_pos (by rw [ht]; simp), ← Hcr.2, ← Hw]
    iexact Hout
  · wpx
    wp_apply wp_set g.Confirmed' s.confirmed k _ { term := sint.Z t, index := sint.Z last } $$ [HConfirmed] as %out #Hout
    · iframe HConfirmed; ipureintro; exact ⟨⟨rfl, rfl⟩, by rw [HWf.len_confirmed]; exact Hk1⟩
    wpx
    iapply HΦ
    have ht : (s.confirmed[sint.nat k]!).term = sint.Z cv.Term' := Hcr.1.symm
    have hne : (s.confirmed[sint.nat k]!).term ≠ sint.Z t := by
      rw [ht]; intro h; exact Hif (by word)
    rw [if_neg (by simpa using hne)]
    iexact Hout

end proof

end HraftCheck
end EtcdGrove
end Perennial
