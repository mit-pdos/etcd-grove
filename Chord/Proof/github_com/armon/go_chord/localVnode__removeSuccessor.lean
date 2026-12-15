/- Lean-first (no Rocq counterpart).

The proof of `localVnode.removeSuccessor.spec`: in the zip form of the successor list (`succZ`), the
entry with `s`'s id, if the scan finds one, is removed by the shift left and the nil appended
(`goRemoveAt_eq`), which keeps the order (`succZ_eraseIdx`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__removeSuccessor
public import Chord.Proof.github_com.armon.go_chord.SuccInsert
public import Perennial.Spec.bytes.Equal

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

theorem localVnode.removeSuccessor.wp_proof
    (wp_Equal : bytes.Equal.spec (GF := GF) (hG := hG)) :
    localVnode.removeSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv s succS succs Hlen
  wp_start as ⟨Hsf, Hss, #Hsl, #Hs⟩
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave ⟨%myId, %zs, #Hz⟩ := succList_zip ok lv succs $$ Hsl
  ihave #Hz2 : succZ (GF := GF) ok lv succs myId zs $$ []
  · iexact Hz
  iunfold succZ at Hz
  icases Hz with ⟨#Hme, %Hzp, #Hzl⟩
  obtain ⟨hzk, heq, hsorted⟩ := Hzp
  iunfold vnodePtr at Hs
  icases Hs with ⟨%sv, %sid, %Hsn, #Hsv, #Hsid, %Hsok⟩
  iStructNamed Hsv
  wp_auto
  ihave %Hssl := ownSlice_len $$ Hss
  have hlen8 : sint.Z succS.len = 8 := by have := Hssl.1; rw [Hlen] at this; word
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "vn" ∷ vn_ptr ↦ lv ∗ "s" ∷ s_ptr ↦ s ∗
      "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* succs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 8⌝ : IProp GF)
      $$ [i vn s Hsf Hss]
  · iexists _
    iframe i vn s Hsf Hss
    ipureintro
    constructor <;> word
  wp_for HI
  wp_if_destruct
  · have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z succS.len := ⟨Hk.1, by assumption⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    list_elem succs (sint.nat k) as p
    wp_apply wp_load_slice_index succS (sint.Z k) succs _ p hb.1 $$ [Hss] as Hss
    · iframe Hss; ipureintro; exact Hp_lookup
    (try wp_auto)
    have hk8 : sint.nat k < 8 := by word
    have hpc : (∃ z, zs[sint.nat k]? = some z ∧ p = z.1) ∨ (zs.length ≤ sint.nat k ∧ p = null) := by
      rw [heq] at Hp_lookup
      by_cases hkz : sint.nat k < zs.length
      · left
        rw [List.getElem?_append_left (by simpa using hkz), List.getElem?_map] at Hp_lookup
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 Hp_lookup
        exact ⟨z, hz, rfl⟩
      · right
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at Hp_lookup
        split at Hp_lookup
        · exact (Option.some.inj Hp_lookup).symm
        · simp at Hp_lookup
    wp_if_destruct
    · -- a nil entry: go on
      (try wp_auto)
      wp_for_post
      iframe
      iexists _
      iframe i vn s Hsf Hss
      ipureintro; constructor <;> word
    rcases hpc with ⟨z, hz, hzp⟩ | ⟨-, hzp⟩
    rotate_left
    · exact absurd hzp Hif
    subst hzp
    have hkz : sint.nat k < zs.length := (List.getElem?_eq_some_iff.1 hz).1
    ihave #Hzz := BigSepL.bigSepL_lookup
      (Φ := fun _ z => iprop(vnodePtr (GF := GF) ok z.1 ∗ vnodeId z.1 z.2)) hz $$ Hzl
    icases Hzz with ⟨-, #Hzi⟩
    iunfold vnodeId at Hzi
    icases Hzi with ⟨%ev, #Hev, #Hevid⟩
    iStructNamed Hev
    (try wp_auto)
    wp_apply wp_Equal ev.Id' sv.Id' DFrac.discard DFrac.discard z.2 sid $$ [] as ⟨-, -⟩
    · iframe Hevid Hsid
    wp_if_destruct
    · -- found: remove it
      (try wp_auto)
      ihave %Hwf := ownSlice_wf $$ Hss
      have hs1 : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z succS.len ∧ sint.Z succS.len ≤ sint.Z succS.cap :=
        ⟨by word, by word, Hwf.2⟩
      rw [ite_eq_left hs1]
      (try wp_auto)
      have hs2 : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z succS.len ∧
          sint.Z succS.len ≤ sint.Z succS.cap := ⟨by word, by word, Hwf.2⟩
      rw [ite_eq_left hs2]
      wp_apply (wp_slice_copy_within succS succs k succS.len (k + W64 1) succS.len
        ⟨by word, by word, by word⟩ ⟨by word, by word, by word⟩) $$ [Hss] as %n ⟨-, Hss⟩
      · iexact Hss
      (try wp_auto)
      have h7 : 0 ≤ sint.Z (succS.len - W64 1) ∧ sint.Z (succS.len - W64 1) < sint.Z succS.len := by
        constructor <;> word
      rw [ite_eq_left h7]
      wp_apply (wp_store_slice_index succS (sint.Z (succS.len - W64 1)) _ null) $$ [Hss] as Hss
      · iframe Hss; ipureintro
        simp only [List.length_append, List.length_take, List.length_drop, subslice, Hlen]
        constructor <;> word
      (try wp_auto)
      wp_for_post
      have e1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      have e2 : sint.nat succS.len = 8 := by word
      have e3 : (sint.Z (succS.len - W64 1)).toNat = 7 := by word
      rw [e1, e2, e3, goRemoveAt_eq succs (sint.nat k) Hlen hk8]
      iapply HΦ
      iexists _
      iframe Hsf Hss
      isplitl
      · iapply succList_of_zip
        iapply (succZ_eraseIdx ok lv succs myId zs (sint.nat k) hkz) $$ Hz2
      · ipureintro
        have : sint.nat k < succs.length := by omega
        simp [List.length_eraseIdx, this]; omega
    · (try wp_auto)
      wp_for_post
      iframe
      iexists _
      iframe i vn s Hsf Hss
      ipureintro; constructor <;> word
  · (try wp_auto)
    iapply HΦ
    iexists succs
    iframe Hsf Hss Hsl
    ipureintro; exact Hlen

end proof

end github_com.armon.go_chord

end Perennial
