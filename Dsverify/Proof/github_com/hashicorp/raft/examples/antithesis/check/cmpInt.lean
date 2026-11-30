/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `cmpInt`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.cmpInt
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

theorem cmpInt.wp_proof : cmpInt.spec (GF := GF) (hG := hG) := by
  intro a b
  wp_start
  wp_auto
  wp_if_destruct
  · iapply HΦ; ipureintro; unfold HraftCheck.cmpInt; rw [if_pos (by word)]; rfl
  · try wp_auto
    wp_if_destruct
    · iapply HΦ; ipureintro; unfold HraftCheck.cmpInt; rw [if_neg (by word), if_pos (by word)]; rfl
    · try wp_auto
      iapply HΦ; ipureintro; unfold HraftCheck.cmpInt; rw [if_neg (by word), if_neg (by word)]; rfl

end proof

end HraftCheck
end EtcdGrove
end Perennial
