/-
The proof of `Net/Spec/models_lab/pbtext/Encoder__String.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.Encoder__String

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

theorem Encoder.String.wp_proof :
    Encoder.String.spec (GF := GF) (hG := hG) := by
  intro e n
  wp_start as He
  iunfold ownEncoderN at He
  icases He with ⟨%enc, %bs, He, Hbs, Hcap, %Hn⟩
  wp_auto
  wp_apply wp_bytes_to_string $$ Hbs as Hbs
  iapply HΦ
  isplitr
  · ipureintro; exact Hn
  unfold ownEncoderN
  iexists _, _
  iframe
  ipureintro; exact Hn

end proof

end models_lab.pbtext
end Perennial
