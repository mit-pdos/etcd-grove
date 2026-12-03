/-
Proof of `assemble64` over its translated body (`encoding/base64`, go1.27.3). Lean-first
(prove-authcrypto, 2026-11-21).
-/
module

public import Spec.encoding.base64.assemble64

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.base64.Assumptions]

theorem base64.assemble64.wp_proof : base64.assemble64.spec (GF := GF) (hG := hG) := by
  intro n1 n2 n3 n4 n5 n6 n7 n8
  wp_start
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ; ipureintro; simp_all
  · try wp_auto
    iapply HΦ; ipureintro; simp_all


theorem base64.assemble64.wp_proof_val : base64.assemble64.spec_val (GF := GF) (hG := hG) := by
  intro n1 n2 n3 n4 n5 n6 n7 n8
  wp_start
  try wp_auto
  wp_if_destruct
  · try wp_auto
    iapply HΦ; ipureintro
    refine ⟨by simp_all, fun h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    exfalso
    exact base64.assemble_or_ff Hif (base64.or_lt64 _ _ (base64.or_lt64 _ _ (base64.or_lt64 _ _ (base64.or_lt64 _ _ (base64.or_lt64 _ _ (base64.or_lt64 _ _ (base64.or_lt64 _ _ h1 h2) h3) h4) h5) h6) h7) h8)
  · try wp_auto
    iapply HΦ; ipureintro
    refine ⟨by simp_all, fun h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    exact base64.assemble64_eq n1 n2 n3 n4 n5 n6 n7 n8 h1 h2 h3 h4 h5 h6 h7 h8

end proof

end EtcdGrove
end Perennial
