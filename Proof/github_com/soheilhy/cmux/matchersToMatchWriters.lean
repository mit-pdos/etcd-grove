/-
The proof of `matchersToMatchWriters`.
-/
module

public import Spec.github_com.soheilhy.cmux.matchersToMatchWriters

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

theorem cmux.matchersToMatchWriters.wp_proof : cmux.matchersToMatchWriters.spec (GF := GF) (hG := hG) := by
  intro sl fs V M
  wp_start as ⟨Hsl, #Hfs⟩
  ihave %hl := ownSlice_len $$ Hsl
  wp_auto
  wp_apply wp_slice_make3 (V := cmux.MatchWriter) (W64 0) sl.len ⟨by decide, hl.2⟩ as %sg ⟨Hsg, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  rw [List.replicate_zero]
  ihave HI : (∃ (i : w64) (f0 : cmux.Matcher) (sg : GoSlice) (gs : List cmux.MatchWriter), "i" ∷ i_ptr ↦ i ∗ "m" ∷ m_ptr ↦ f0 ∗
    "mws" ∷ mws_ptr ↦ sg ∗ "Hsg" ∷ sg ↦* gs ∗ "Hcap" ∷ ownSliceCap cmux.MatchWriter sg (DFrac.own 1) ∗
    "#Hgs" ∷ ([∗list] g ∈ gs, cmux.matchWriterOk g V M) ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ fs.length⌝ : IProp GF)
    $$ [i m mws Hsg Hcap]
  · iexists _, _, sg, []
    simp only [named]
    iframe
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · ipureintro; constructor <;> word
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.nat i < fs.length := by word
    obtain ⟨f, Hfi⟩ : ∃ f, fs[sint.nat i]? = some f := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z sl.len := ⟨Hi.1, by word⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z i) fs _ f Hi.1 $$ [$Hsl] as Hsl
    · ipureintro; exact Hfi
    ihave #Hf := BigSepL.bigSepL_lookup (i := sint.nat i) Hfi $$ Hfs
    ipersist cm
    simp only [recv_eq_func_mk]
    wp_apply wp_slice_literal (V := cmux.MatchWriter) [_]
    isplitr
    · ipureintro; rfl
    iintro %s1 ⟨Hs1, -⟩
    wp_auto
    wp_apply wp_slice_append (V := cmux.MatchWriter) $$ [$Hsg $Hcap $Hs1] as %sg' ⟨Hsg, Hcap, -⟩
    (try wp_auto)
    wp_for_post
    iframe HΦ Hsl «$res0»
    iexists i + W64 1, f, sg', _
    simp only [named]
    iframe i m mws Hsg Hcap
    isplit
    · iapply BigSepL.bigSepL_append.2
      iframe Hgs
      iapply BigSepL.bigSepL_singleton.2
      iunfold cmux.matcherOk at Hf
      unfold cmux.matchWriterOk
      iintro !> %wi %r %N %S !> %Ψ H HΨ
      wp_auto
      wp_bind (App (Val #f) _)
      iapply Hf $$ %r %N %S H
      iintro !> %b H
      wp_auto
      iapply HΨ $$ H
    · ipureintro; constructor <;> word
  · iapply HΦ
    iframe Hsg Hgs

end proof

end EtcdGrove
end Perennial
