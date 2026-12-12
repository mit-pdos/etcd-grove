/- Lean-first (no Rocq counterpart).

The proof of `Ring.Less.spec`, over `bytes.Compare`'s spec.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__Less
public import Perennial.Spec.bytes.Compare

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem Ring.Less.wp_proof (wp_Compare : bytes.Compare.spec (GF := GF) (hG := hG)) :
    Ring.Less.spec (GF := GF) (hG := hG) := by
  intro r vsl l i j a b hi hj ha hb
  wp_start as Hown
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  iunfold ringSortOwn at Hown
  icases Hown with ⟨Hv, Hx, #Hids⟩
  have ha' : (l.map Prod.fst)[sint.nat i]? = some a.1 := by simp [ha]
  have hb' : (l.map Prod.fst)[sint.nat j]? = some b.1 := by simp [hb]
  ihave #Ha := BigSepL.bigSepL_lookup (Φ := fun _ x => vnIdAt (GF := GF) x.1 x.2) ha $$ Hids
  ihave #Hb := BigSepL.bigSepL_lookup (Φ := fun _ x => vnIdAt (GF := GF) x.1 x.2) hb $$ Hids
  iunfold vnIdAt at Ha Hb
  icases Ha with ⟨%va, #Hva, #Hida⟩
  icases Hb with ⟨%vb, #Hvb, #Hidb⟩
  iStructNamedSuffix Hva "a"
  iStructNamedSuffix Hvb "b"
  ihave %Hlen := ownSlice_len $$ Hx
  have hil : sint.Z i < sint.Z vsl.len := by
    have := (List.getElem?_eq_some_iff.1 ha').1; word
  have hjl : sint.Z j < sint.Z vsl.len := by
    have := (List.getElem?_eq_some_iff.1 hb').1; word
  wp_auto
  rw [ite_eq_left ⟨hi, hil⟩]
  wp_apply wp_load_slice_index vsl (sint.Z i) _ (DFrac.own 1) a.1 hi $$ [Hx] as Hx
  · iframe; ipureintro; exact ha'
  wp_auto
  rw [ite_eq_left ⟨hj, hjl⟩]
  wp_apply wp_load_slice_index vsl (sint.Z j) _ (DFrac.own 1) b.1 hj $$ [Hx] as Hx
  · iframe; ipureintro; exact hb'
  wp_apply wp_Compare _ _ DFrac.discard DFrac.discard a.2 b.2 $$ [] as -
  · iframe Hida Hidb
  (try wp_auto)
  iapply HΦ
  iunfold ringSortOwn
  iframe Hv Hx Hids
  ipureintro
  unfold idLt bytes.compareResult
  have n0 : (W64 0 : w64) ≠ W64 (-1) := by decide
  have n1 : (W64 1 : w64) ≠ W64 (-1) := by decide
  by_cases h : go.GoStringLt a.2 b.2
  · simp [h]
  · by_cases h2 : a.2 = b.2
    · simp only [h, h2, ↓reduceIte] at n0 ⊢; simp_all
    · simp only [h, h2, ↓reduceIte] at n1 ⊢; simp_all

end proof

end github_com.armon.go_chord

end Perennial
