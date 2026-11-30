/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): the proof of `Event.need`, the template of
a bit-set test (`has_bit_iff`: the Go's `uint32` test is the Lean's `Nat` one).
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
  obtain ⟨h1, h2⟩ := (Event.need_ok_iff ev _).1 Hn
  have hb := need_bits (f := f) Hr.1 Hr.2.1 ⟨h1, h2⟩
  wp_auto
  wp_if_destruct <;> try (exfalso; first | exact hb.1 Hif | exact Hif hb.2)
  all_goals try wp_auto
  all_goals wp_if_destruct <;> try (exfalso; first | exact hb.1 Hif | exact Hif hb.2)
  all_goals try wp_auto
  all_goals (iapply HΦ; iempintro)

end proof

end HraftCheck
end EtcdGrove
end Perennial
