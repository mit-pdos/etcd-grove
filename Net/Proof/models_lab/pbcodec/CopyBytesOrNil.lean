/-
The proof of `Net/Spec/models_lab/pbcodec/CopyBytesOrNil.lean`: nil for an empty `v`, else
`CopyBytes(v)`.
-/
module

public import Net.Spec.models_lab.pbcodec.CopyBytesOrNil
public import Net.Spec.models_lab.pbcodec.CopyBytes

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem CopyBytesOrNil.wp_proof (wp_CopyBytes : CopyBytes.spec (GF := GF) (hG := hG)) :
    CopyBytesOrNil.spec (GF := GF) (hG := hG) := by
  intro v dq vs
  wp_start as Hv
  ihave %Hlen := ownSlice_len _ _ _ $$ Hv
  wp_auto
  wp_if_destruct
  · have hvs : vs = [] := by
      apply List.eq_nil_of_length_eq_zero; word
    subst hvs
    iapply HΦ
    iframe Hv
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; intro _; rfl
    · iapply ownSliceCap_nil
  · wp_apply wp_CopyBytes $$ [$Hv] as %s ⟨Hs, Hc, -, Hv⟩
    iapply HΦ
    iframe
    ipureintro
    intro hvs
    subst hvs
    exfalso; apply Hif; simp at Hlen ⊢; word

end proof

end models_lab.pbcodec
end Perennial
