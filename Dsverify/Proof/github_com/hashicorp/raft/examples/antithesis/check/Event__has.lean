/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `Event.has`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__has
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

theorem Event.has.wp_proof : Event.has.spec (GF := GF) (hG := hG) := by
  intro e ev f
  wp_start as #He
  iunfold eventRO at He
  icases He with ⟨%g, #Hp, %Hr, -, -⟩
  iStructNamed Hp
  wp_auto
  have hv : (!decide (g.Has' &&& f = W32 0)) = ev.has_ (uint.nat f) := by
    rw [decide_has_bit Hr.1]
    unfold Event.has_
    cases h : decide (ev.has &&& uint.nat f = 0) <;> simp_all
  rw [hv]
  iapply HΦ
  ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
