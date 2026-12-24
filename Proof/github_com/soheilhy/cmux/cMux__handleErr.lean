/-
The proof of `(*cMux).handleErr`.
-/
module

public import Spec.github_com.soheilhy.cmux.cMux__handleErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.cMux.handleErr.wp_proof : cmux.cMux.handleErr.spec (GF := GF) (hG := hG) := by
  intro m l donec err
  wp_start as ⟨#Hf, #He⟩
  iunfold cmux.muxFields at Hf
  icases Hf with ⟨%errh, %γd, -, -, #Hh, -, -, -, -, #Hherr⟩
  iunfold netErrOk at He
  icases He with ⟨%ii, %h, -, -, #HT, -⟩
  obtain ⟨rfl, -⟩ := h
  wp_auto
  wp_bind (App (Val #errh) _)
  iapply Hherr
  inext
  wp_auto
  cases hts : go.typeSetContains ii.ty _root_.Perennial.net.Error.ty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial
  · simp only [↓reduceIte]
    wp_auto
    iunfold boolMethodOk at HT
    icases HT with (%hn | #HT)
    · exfalso
      simp only [go.typeSetContains_underlying, go.typeSetElemsContains_nil, go.typeSetElemsContains_cons,
        Bool.and_eq_true] at hts
      have h2 := hts.2.1
      simp only [go.typeSetElemContains, hn] at h2
      simp at h2
    · wp_bind (App (Val #(methods ii.ty go!"Temporary" ii.v)) (Val #()))
      iapply HT
      inext
      iintro %b
      wp_auto
      iapply HΦ
      itrivial

end proof

end EtcdGrove
end Perennial
