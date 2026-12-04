/-
The proof of `jsoncodec.hexVal` (`Net/Spec/models_lab/jsoncodec/hexVal.lean`).
-/
module

public import Net.Spec.models_lab.jsoncodec.hexVal
public import Net.Proof.models_lab.jsoncodec.DecBase
public import Net.Proof.models_lab.jsoncodec.ScanString

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.jsoncodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

set_option goose.wp.extras true

theorem hexVal.wp_proof : hexVal.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  wp_auto
  wp_apply wp_isDigit c
  have hc := c.isLt
  wp_if_destruct
  · have e : W64 ((hexN c : Nat) : Int) = W64 (uint.Z (c - W8 48)) := by
      unfold hexN
      rw [if_pos Hif]
      simp only [JsonScan.isDig, Bool.and_eq_true, decide_eq_true_eq] at Hif
      bv_omega
    rw [e]
    iapply HΦ
    itrivial
  · sorry

end proof

end models_lab.jsoncodec
end Perennial
