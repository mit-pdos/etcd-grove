/- Lean-first (no Rocq counterpart).

The proof of `Ring.Swap.spec`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__Swap
public import Perennial.Proof.sort.SorterBasics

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

theorem Ring.Swap.wp_proof : Ring.Swap.spec (GF := GF) (hG := hG) := by
  intro r vsl l i j a b hi hj ha hb
  wp_start as Hown
  iunfold ringSortOwn at Hown
  icases Hown with ⟨Hv, Hx, #Hids⟩
  have ha' : (l.map Prod.fst)[sint.nat i]? = some a.1 := by simp [ha]
  have hb' : (l.map Prod.fst)[sint.nat j]? = some b.1 := by simp [hb]
  ihave %Hlen := ownSlice_len $$ Hx
  have hil : sint.Z i < sint.Z vsl.len := by
    have := (List.getElem?_eq_some_iff.1 ha').1; word
  have hjl : sint.Z j < sint.Z vsl.len := by
    have := (List.getElem?_eq_some_iff.1 hb').1; word
  wp_auto
  rw [ite_eq_left ⟨hi, hil⟩]
  wp_auto
  rw [ite_eq_left ⟨hj, hjl⟩]
  wp_auto
  rw [ite_eq_left ⟨hj, hjl⟩]
  wp_apply wp_load_slice_index vsl (sint.Z j) _ (DFrac.own 1) b.1 hj $$ [Hx] as Hx
  · iframe; ipureintro; exact hb'
  wp_auto
  rw [ite_eq_left ⟨hi, hil⟩]
  wp_apply wp_load_slice_index vsl (sint.Z i) _ (DFrac.own 1) a.1 hi $$ [Hx] as Hx
  · iframe; ipureintro; exact ha'
  have hil' : sint.Z i < (l.map Prod.fst).length := by word
  have hjl' : sint.Z j < ((l.map Prod.fst).set (sint.nat i) b.1).length := by
    simp only [List.length_set]; word
  wp_apply wp_store_slice_index vsl (sint.Z i) _ b.1 $$ [Hx] as Hx
  · iframe; ipureintro; exact ⟨hi, hil'⟩
  wp_apply wp_store_slice_index vsl (sint.Z j) _ a.1 $$ [Hx] as Hx
  · iframe; ipureintro; exact ⟨hj, hjl'⟩
  iapply HΦ
  iunfold ringSortOwn
  iframe Hv
  isplitl [Hx]
  · simp only [List.map_set]
    iexact Hx
  · rw [sort.swap_set_comm l (sint.nat i) (sint.nat j) a b ha hb]
    iapply (BigSepL.bigSepL_perm (Φ := fun x => vnIdAt (GF := GF) x.1 x.2)
      (slices.swap_perm l (sint.nat i) (sint.nat j) a b ha hb)).1
    iexact Hids

end proof

end github_com.armon.go_chord

end Perennial
