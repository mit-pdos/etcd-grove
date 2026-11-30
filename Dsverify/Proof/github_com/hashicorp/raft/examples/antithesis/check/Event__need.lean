/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Event.need`.
-/
module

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

theorem Event.need.wp_proof : Event.need.spec (GF := GF) (hG := hG) := by
  intro e ev f
  wp_start as ⟨#He, %Hn⟩
  iunfold eventRO at He
  icases He with ⟨%g, #Hp, %Hr, -, -⟩
  iStructNamed Hp
  obtain ⟨hhas, hbad, -⟩ := Hr
  unfold Event.need at Hn
  wp_auto
  wp_if_destruct
  · exfalso
    rw [ite_eq_left_of_eq_true _ _ (eq_true ((has_bit_iff hhas).1 Hif))] at Hn
    exact evalError_ne_ok _ _ Hn
  have h1 : ¬ ev.has &&& uint.nat f = 0 := fun h => Hif ((has_bit_iff hhas).2 h)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at Hn
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro; trivial
  · exfalso
    have h2 : ev.bad &&& uint.nat f ≠ 0 := fun h => Hif ((has_bit_iff hbad).2 h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at Hn
    exact evalError_ne_ok _ _ Hn

end proof

end HraftCheck
end EtcdGrove
end Perennial
