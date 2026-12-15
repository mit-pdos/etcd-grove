/- Lean-first (no Rocq counterpart).

The proof of `localVnode.insertSuccessor.spec`: in the zip form of the successor list (`succZ`), the
scan passes entries before the new id (neither equal nor `between(vn, e, s)`: `ringBefore_of_not_between`)
and inserts it at the first nil (`set_eq_insert_null`) or before the first entry after it
(`goShiftRight_eq`), which keeps the order (`succZ_insert`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__insertSuccessor
public import Chord.Spec.github_com.armon.go_chord.between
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

theorem localVnode.insertSuccessor.wp_proof
    (wp_Equal : bytes.Equal.spec (GF := GF) (hG := hG))
    (wp_between : between.spec (GF := GF) (hG := hG)) :
    localVnode.insertSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv s succS succs Hlen
  wp_start as ⟨Hsf, Hss, #Hsl, #Hs⟩
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave ⟨%myId, %zs, #Hz⟩ := succList_zip ok lv succs $$ Hsl
  wp_auto
  wp_if_destruct
  · -- nil: nothing to insert
    (try wp_auto)
    iapply HΦ
    iexists succs
    iframe Hsf Hss Hsl
    ipureintro; exact Hlen
  iunfold optVnodePtr at Hs
  icases Hs with (%Hn | #Hs)
  · exact absurd Hn Hif
  ihave #Hs2 : vnodePtr (GF := GF) ok s $$ []
  · iexact Hs
  iunfold vnodePtr at Hs
  icases Hs with ⟨%sv, %sid, %Hsn, #Hsv, #Hsid, %Hsok⟩
  iStructNamed Hsv
  ihave #Hz2 : succZ (GF := GF) ok lv succs myId zs $$ []
  · iexact Hz
  iunfold succZ at Hz
  icases Hz with ⟨#Hme, %Hzp, #Hzl⟩
  iunfold vnodeId at Hme
  icases Hme with ⟨%mv, #Hmv, #Hmid⟩
  iStructNamed Hmv
  (try wp_auto)
  obtain ⟨hzk, heq, hsorted⟩ := Hzp
  wp_apply wp_Equal sv.Id' mv.Id' DFrac.discard DFrac.discard sid myId $$ [] as ⟨-, -⟩
  · iframe Hsid Hmid
  wp_if_destruct
  · -- the vnode itself
    (try wp_auto)
    iapply HΦ
    iexists succs
    iframe Hsf Hss Hsl
    ipureintro; exact Hlen
  have hsm : sid ≠ myId := by simpa using Hif
  ihave %Hssl := ownSlice_len $$ Hss
  have hlen8 : sint.Z succS.len = 8 := by have := Hssl.1; rw [Hlen] at this; word
  ihave HI : (∃ k : w64, "i" ∷ i_ptr ↦ k ∗ "vn" ∷ vn_ptr ↦ lv ∗ "s" ∷ s_ptr ↦ s ∗
      "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* succs ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 8 ∧ sint.nat k ≤ zs.length ∧
        ∀ j z, j < sint.nat k → zs[j]? = some z → ringBefore myId z.2 sid⌝ : IProp GF)
      $$ [i vn s Hsf Hss]
  · iexists _
    iframe i vn s Hsf Hss
    ipureintro
    refine ⟨by word, by word, by word, ?_⟩
    intro j z hj; have : sint.nat (W64 0) = 0 := by word
    omega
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
    · -- the first nil: store `s` there
      rcases hpc with ⟨z, hz, hzp⟩ | ⟨hkz, -⟩
      · ihave #Hzz := BigSepL.bigSepL_lookup
          (Φ := fun _ z => iprop(vnodePtr (GF := GF) ok z.1 ∗ vnodeId z.1 z.2)) hz $$ Hzl
        icases Hzz with ⟨#Hzp, -⟩
        iunfold vnodePtr at Hzp
        icases Hzp with ⟨%_, %_, %Hzn, -⟩
        exact absurd hzp.symm Hzn
      have hkn : sint.nat k = zs.length := by omega
      (try wp_auto)
      rw [ite_eq_left hb]
      wp_apply (wp_store_slice_index succS (sint.Z k) _ s) $$ [Hss] as Hss
      · iframe Hss; ipureintro; rw [Hlen]; constructor <;> word
      (try wp_auto)
      wp_for_post
      have hset : succs.set (sint.Z k).toNat s =
          (succs.take zs.length ++ s :: succs.drop zs.length).take succs.length := by
        have h1 : (sint.Z k).toNat = zs.length := hkn
        rw [h1]
        have hm : 0 < succs.length - zs.length := by omega
        have := set_eq_insert_null (zs.map Prod.fst) (succs.length - zs.length) s hm
        simp only [List.length_map] at this
        rw [← heq] at this
        exact this
      rw [hset]
      iapply HΦ
      iexists _
      iframe Hsf Hss
      have hbf : ∀ j z, j < zs.length → zs[j]? = some z → ringBefore myId z.2 sid :=
        fun j z hj hz => Hk.2.2.2 j z (by omega) hz
      have haf : ∀ z, zs[zs.length]? = some z → ringBefore myId sid z.2 := by
        intro z hz; simp at hz
      isplitl
      · iapply succList_of_zip
        iapply (succZ_insert ok lv succs myId zs zs.length s sid (Nat.le_refl _) hsm hbf haf) $$ Hz2 Hs2
        iunfold vnodeId; iexists sv; iframe Hsv Hsid
      · ipureintro; simp; omega
    · -- a non-nil entry `z`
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
      · -- already listed
        (try wp_auto)
        wp_for_post
        iapply HΦ
        iexists succs
        iframe Hsf Hss Hsl
        ipureintro; exact Hlen
      have hne : z.2 ≠ sid := by simpa using Hif
      (try wp_auto)
      wp_apply wp_between mv.Id' ev.Id' sv.Id' DFrac.discard DFrac.discard DFrac.discard myId z.2 sid
        $$ [] as ⟨-, -, -⟩
      · iframe Hmid Hevid Hsid
      wp_if_destruct
      · -- `s` goes before `z`: shift right from `k`
        have hbw : ringBetween myId z.2 sid := by simpa using Hif
        (try wp_auto)
        ihave %Hwf := ownSlice_wf $$ Hss
        have hs1 : 0 ≤ sint.Z (k + W64 1) ∧ sint.Z (k + W64 1) ≤ sint.Z succS.len ∧
            sint.Z succS.len ≤ sint.Z succS.cap := ⟨by word, by word, Hwf.2⟩
        rw [ite_eq_left hs1]
        (try wp_auto)
        have hs2 : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (succS.len - W64 1) ∧
            sint.Z (succS.len - W64 1) ≤ sint.Z succS.cap := ⟨by word, by word, by have := Hwf.2; word⟩
        rw [ite_eq_left hs2]
        wp_apply (wp_slice_copy_within succS succs (k + W64 1) succS.len k (succS.len - W64 1)
          ⟨by word, by word, by word⟩ ⟨by word, by word, by word⟩) $$ [Hss] as %n ⟨-, Hss⟩
        · iexact Hss
        (try wp_auto)
        rw [ite_eq_left hb]
        wp_apply (wp_store_slice_index succS (sint.Z k) _ s) $$ [Hss] as Hss
        · iframe Hss; ipureintro
          simp only [List.length_append, List.length_take, List.length_drop, subslice, Hlen]
          constructor <;> word
        (try wp_auto)
        wp_for_post
        have e1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        have e2 : sint.nat succS.len = 8 := by word
        have e3 : sint.nat (succS.len - W64 1) = 7 := by word
        have e4 : (sint.Z k).toNat = sint.nat k := rfl
        rw [e1, e2, e3, e4, goShiftRight_eq succs s (sint.nat k) Hlen hk8]
        have hbf : ∀ j y, j < sint.nat k → zs[j]? = some y → ringBefore myId y.2 sid := Hk.2.2.2
        have haf : ∀ y, zs[sint.nat k]? = some y → ringBefore myId sid y.2 := by
          intro y hy; rw [hz] at hy; cases hy
          exact ringBefore_of_between (fun h => hne h.symm) hbw
        iapply HΦ
        iexists _
        iframe Hsf Hss
        isplitl
        · have key := succZ_insert (GF := GF) ok lv succs myId zs (sint.nat k) s sid (by omega) hsm hbf haf
          rw [Hlen] at key
          iapply succList_of_zip
          iapply key $$ Hz2 Hs2
          iunfold vnodeId; iexists sv; iframe Hsv Hsid
        · ipureintro; simp; omega
      · -- `z` is before `s`: go on
        have hnb : ¬ ringBetween myId z.2 sid := by simpa using Hif
        (try wp_auto)
        wp_for_post
        iframe
        iexists _
        iframe i vn s Hsf Hss
        ipureintro
        have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        refine ⟨by word, by word, by rw [hk1]; omega, ?_⟩
        intro j y hj hy
        rw [hk1] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Hk.2.2.2 j y hj hy
        · rw [hz] at hy; cases hy
          exact ringBefore_of_not_between hne hsm hnb
  · -- every entry before `s`: a full list, unchanged
    (try wp_auto)
    iapply HΦ
    iexists succs
    iframe Hsf Hss Hsl
    ipureintro; exact Hlen

end proof

end github_com.armon.go_chord

end Perennial
