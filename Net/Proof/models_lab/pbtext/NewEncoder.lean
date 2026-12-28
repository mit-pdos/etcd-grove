/-
The proof of `Net/Spec/models_lab/pbtext/NewEncoder.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.NewEncoder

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

theorem NewEncoder.wp_proof :
    NewEncoder.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hc := ownSliceCap_nil (V := w8) (GF := GF)
  iapply HΦ
  unfold ownEncoderN
  iexists _, []
  iframe
  isplitl [Hn]
  · iexact Hn
  isplitl [Hc]
  · iexact Hc
  ipureintro; simp

end proof

end models_lab.pbtext
end Perennial
