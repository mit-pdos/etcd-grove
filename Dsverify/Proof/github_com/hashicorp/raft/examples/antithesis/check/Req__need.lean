/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Req.need`.
-/
module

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

theorem Req.need.wp_proof : Req.need.spec (GF := GF) (hG := hG) := by
  intro rp r f
  wp_start as ⟨#Hr0, %Hn⟩
  iunfold reqPtrRO at Hr0
  icases Hr0 with ⟨%g, #Hp, Hq⟩
  iunfold reqRO at Hq
  icases Hq with ⟨%Hr, #Hl⟩
  iStructNamed Hp
  have hhas := Hr.1
  have hbad := Hr.2.1
  unfold Req.need at Hn
  wp_auto
  wp_if_destruct
  · exfalso
    rw [ite_eq_left_of_eq_true _ _ (eq_true ((has_bit_iff hhas).1 Hif))] at Hn
    exact evalError_ne_ok _ _ Hn
  have h1 : ¬ r.has &&& uint.nat f = 0 := fun h => Hif ((has_bit_iff hhas).2 h)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at Hn
  try wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro; trivial
  · exfalso
    have h2 : r.bad &&& uint.nat f ≠ 0 := fun h => Hif ((has_bit_iff hbad).2 h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at Hn
    exact evalError_ne_ok _ _ Hn

end proof

end HraftCheck
end EtcdGrove
end Perennial
