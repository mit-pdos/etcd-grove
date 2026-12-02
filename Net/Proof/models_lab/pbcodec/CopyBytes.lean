/-
The proof of `Net/Spec/models_lab/pbcodec/CopyBytes.lean`: `make([]byte, 0, len(v))`, then `append`.
The copy of an empty `v` is not nil: `make` with capacity 0 returns a slice whose pointer is not
null (Perennial's `wp_slice_make3`, its capacity-0 case, by `GoPrealloc`), which `append` of nothing
keeps; Perennial's spec of `make` does not say so, so its body is stepped here (recorded in
`notes/perennial-changes.md`).
-/
module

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

theorem CopyBytes.wp_proof : CopyBytes.spec (GF := GF) (hG := hG) := by
  intro v dq vs
  wp_start as Hv
  ihave %Hlen := ownSlice_len _ _ _ $$ Hv
  wp_auto
  by_cases hv0 : vs = []
  · subst hv0
    have hl0 : v.len = W64 0 := by simp at Hlen; word
    rw [hl0]
    wp_func_call
    wp_call
    wp_apply wp_GoPrealloc as %p %hnn
    wp_bind
    iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) v _
      ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hl0]; decide⟩
      (by rw [hl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
    wp_apply (wp_slice_copy_of_len_zero (V := w8) _ v hl0)
    isplitr
    · ipureintro; exact isPanic_intoVal _
    imodintro
    wp_auto
    rw [hl0]
    have hptr : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).ptr = p := by
      simp only [slice.slice, sliceIndexRef]
      rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    have hSl : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).len = W64 0 := by
      simp only [slice.slice]; decide
    have hSc : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).cap = W64 0 := by
      simp only [slice.slice]; decide
    iapply HΦ
    isplitl []
    · iapply ownSlice_empty (V := w8) (DFrac.own 1) _ (by rw [hSl]; rfl) (by rw [hSc]; decide)
      rw [hptr]
      iapply array_empty _ _ hnn
    isplitl []
    · iapply ownSliceCap_empty (V := w8) _ (by rw [hSl, hSc]) (by rw [hSl]; decide)
    isplitl []
    · ipureintro
      intro e
      apply hnn
      rw [← hptr, e]; rfl
    iexact Hv
  · wp_apply (wp_slice_make3 (V := w8) (W64 0) v.len ⟨by word, by word⟩) as %sl ⟨Hsl, Hcap, %Hc⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hv] as %s' ⟨Hs', Hcap', Hv⟩
    simp only [List.replicate_zero, List.nil_append]
    ihave %Hl' := ownSlice_len _ _ _ $$ Hs'
    iapply HΦ
    iframe
    ipureintro
    intro e; subst e
    apply hv0
    apply List.eq_nil_of_length_eq_zero
    rw [Hl'.1]; rfl

end proof

end models_lab.pbcodec
end Perennial
