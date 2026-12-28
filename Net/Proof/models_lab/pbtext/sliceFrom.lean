/-
The proof of `Net/Spec/models_lab/pbtext/sliceFrom.lean`.
-/
module

public import Net.Spec.models_lab.pbtext.sliceFrom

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

theorem sliceFrom.wp_proof :
    sliceFrom.spec (GF := GF) (hG := hG) := by
  intro b n dq bs h0 h1
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by word, by word, by have := Hwf.2; omega⟩)]
  wp_auto
  icases (ownSlice_split_all n b dq bs ⟨by word, by word⟩).1 $$ Hb with ⟨H1, H2⟩
  iapply HΦ
  isplitl [H2]
  · iexact H2
  · iintro H2
    iapply (ownSlice_split_all n b dq bs ⟨by word, by word⟩).2
    iframe

end proof

end models_lab.pbtext
end Perennial
