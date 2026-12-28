/-
The proof of `Net/Spec/models_lab/pbtext/Encoder__WriteBool.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.Encoder__WriteBool
public import Net.Spec.models_lab.pbtext.Encoder__WriteLiteral

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbtext

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

set_option goose.wp.extras true

theorem Encoder.WriteBool.wp_proof
    (wp_WriteLiteral : Encoder.WriteLiteral.spec (GF := GF) (hG := hG)) :
    Encoder.WriteBool.spec (GF := GF) (hG := hG) := by
  intro e n b
  wp_start as He
  wp_auto
  wp_if_destruct
  · wp_apply wp_WriteLiteral $$ [$He] as He
    iapply HΦ
    iapply (ownEncoderN_mono e (by simp <;> omega)) $$ He
  · wp_apply wp_WriteLiteral $$ [$He] as He
    iapply HΦ
    iapply (ownEncoderN_mono e (by simp <;> omega)) $$ He

end proof

end models_lab.pbtext
end Perennial
