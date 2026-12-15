/- Lean-first (no Rocq counterpart).

The proof of `Ring.setLocalSuccessors.spec`, over its callees' specs: for each local vnode, under its lock
(whose flag half agrees with the creator's `false`, so its 8 successors are nil), the 7 others in
ring order are written (each `ok`: `vnLocal`'s embedded `Vnode`), the last stays nil (`succShape`: 7
non-nils, one nil), and the flag turns `true` with both halves.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__setLocalSuccessors
public import Chord.Spec.github_com.armon.go_chord.min
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Chord.Spec.github_com.armon.go_chord.localVnode__insertSuccessor
public import Chord.Proof.github_com.armon.go_chord.SuccList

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

theorem Ring.setLocalSuccessors.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_min : min.spec (GF := GF) (hG := hG))
    (wp_insertSuccessor : localVnode.insertSuccessor.spec (GF := GF) (hG := hG)) :
    Ring.setLocalSuccessors.spec (GF := GF) (hG := hG) := by
  intro ok r lt t vsl lvs γs
  wp_start as ⟨#Hsh, #Hvs, #Hsl, %Hl8, Hlvs⟩
  unfold isRingSharedAt
  icases Hsh with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, -⟩
  iStructNamed Hcv
  obtain ⟨⟨Hnv, Hns, -, -⟩, -⟩ := Hcok
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len $$ Hsl
  have hlen8 : vsl.len = W64 8 := by
    have := Hlen.1; have := Hlen.2; word
  wp_auto
  rw [Hns, hlen8]
  wp_apply wp_min
  (try wp_auto)
  ihave %Hlg := BigSepL2.bigSepL2_length $$ Hlvs
  icases (BigSepL2.bigSepL2_sep_eqv).1 $$ Hlvs with ⟨#Hloc, Hgh⟩
  ihave HI : (∃ (j : Nat) (vv : Loc) (xv : w64), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "vnode" ∷ vnode_ptr ↦ vv ∗ "idx" ∷ idx_ptr ↦ xv ∗
      "Hgh" ∷ ([∗list] lv;γ ∈ lvs.drop j;γs.drop j, dghostVar γ (DFrac.own (1 : Qp).half) false) ∗
      "%Hj" ∷ ⌜j ≤ 8⌝ : IProp GF) $$ [i vnode idx Hgh]
  · iexists 0, _, _
    iframe i vnode idx
    isplitl
    · simp only [List.drop_zero]; iexact Hgh
    · ipureintro; omega
  wp_for HI
  by_cases hj : j < 8
  · have hc : sint.Z (W64 (j : Int)) < sint.Z vsl.len := by rw [hlen8]; word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨lv, hlv⟩ : ∃ x, lvs[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨γ, hγ⟩ : ∃ x, γs[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    wp_apply (wp_load_slice_index vsl (sint.Z (W64 (j : Int))) lvs _ lv h0) $$ [] as -
    · iframe Hsl; ipureintro; rw [hsj]; exact hlv
    ihave #Hlv := BigSepL2.bigSepL2_lookup (Φ := fun _ lv γ => vnLocalG (GF := GF) ok r lv γ)
      hlv hγ $$ Hloc
    rw [List.drop_eq_getElem_cons (l := lvs) (i := j) (by omega), List.drop_eq_getElem_cons (l := γs) (i := j) (by omega)]
    have e1 : lvs[j]'(by omega) = lv := (List.getElem_of_getElem? hlv).2
    have e2 : γs[j]'(by omega) = γ := (List.getElem_of_getElem? hγ).2
    simp only [e1, e2]
    icases Hgh with ⟨Hg, Hgh⟩
    ihave #Hlv' := Hlv
    iunfold vnLocalG at Hlv'
    icases Hlv' with ⟨#Hvp, #Hring, #Hmu⟩
    icases Hmu with ⟨%γHmu, #Hmu⟩
    wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
    iunfold vnLockInv at Hinv
    icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
      Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
    ihave %Heq := dghostVar_agree γ false _ started _ $$ Hg Hg2
    subst Heq
    obtain ⟨hsl, hfl, hlf0, hlf1, -, hnull⟩ := Hinvp
    have hrep : succs = List.replicate 8 null := by
      apply List.eq_replicate_iff.2
      exact ⟨hsl, hnull rfl⟩
    subst hrep
    (try wp_auto)
    ihave HJ : (∃ (m : Nat) (ss : List Loc), "i" ∷ i_ptr ↦ W64 (m : Int) ∗
        "Hsf" ∷ lv.[localVnode, go!"successors"] ↦ succS ∗ "Hss" ∷ succS ↦* ss ∗
        "#Hsuc" ∷ succList ok lv ss ∗
        "%Hm" ∷ ⌜ss.length = 8 ∧ m ≤ 7⌝ : IProp GF) $$ [i Hsf Hss]
    · iexists (0 : Nat), List.replicate 8 null
      iframe i Hsf Hss Hsp
      ipureintro; simp
    wp_for HJ
    obtain ⟨hsl8, hm7⟩ := Hm
    by_cases hm : m < 7
    · have hc2 : sint.Z (W64 (m : Int)) < sint.Z (W64 8 - W64 1) := by word
      simp only [decide_eq_true hc2, ↓reduceIte]
      wp_auto
      have hk : sint.Z (BitVec.srem (W64 (j : Int) + W64 (m : Int) + W64 1) (W64 8)) =
          (((j + m + 1) % 8 : Nat) : Int) := by
        have key : ∀ (a : Fin 8) (b : Fin 7),
            sint.Z (BitVec.srem (W64 ((a : Nat) : Int) + W64 ((b : Nat) : Int) + W64 1) (W64 8)) =
              ((((a : Nat) + (b : Nat) + 1) % 8 : Nat) : Int) := by decide
        exact key ⟨j, hj⟩ ⟨m, hm⟩
      have hkl : (j + m + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      have hkb : 0 ≤ sint.Z (BitVec.srem (W64 (j : Int) + W64 (m : Int) + W64 1) (W64 8)) ∧
          sint.Z (BitVec.srem (W64 (j : Int) + W64 (m : Int) + W64 1) (W64 8)) < sint.Z vsl.len := by
        rw [hk, hlen8]; constructor <;> word
      simp only [hkb, _root_.and_self, ↓reduceIte]
      obtain ⟨lv2, hlv2⟩ : ∃ x, lvs[(j + m + 1) % 8]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨γ2, hγ2⟩ : ∃ x, γs[(j + m + 1) % 8]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      wp_apply (wp_load_slice_index vsl _ lvs _ lv2 hkb.1) $$ [] as -
      · iframe Hsl; ipureintro; rw [hk, Int.toNat_natCast]; exact hlv2
      ihave #Hlv2 := BigSepL2.bigSepL2_lookup (Φ := fun _ lv γ => vnLocalG (GF := GF) ok r lv γ)
        hlv2 hγ2 $$ Hloc
      iunfold vnLocalG at Hlv2
      icases Hlv2 with ⟨#Hvp2, -, -⟩
      (try wp_auto)
      wp_apply (wp_insertSuccessor ok lv (lv2.[localVnode, go!"Vnode"]) succS ss hsl8) $$ [Hsf Hss]
        as ⟨%ss', Hsf, Hss, #Hsl', %Hl'⟩
      · iframe Hsf Hss Hsuc
        iunfold optVnodePtr; iright; iexact Hvp2
      (try wp_auto)
      wp_for_post
      iframe
      iexists m + 1, ss'
      have hw1 : W64 (m : Int) + W64 1 = W64 ((m + 1 : Nat) : Int) := by word
      rw [hw1]
      iframe i Hsf Hss Hsl'
      ipureintro; exact ⟨Hl', by omega⟩
    · have hm7' : m = 7 := by omega
      subst hm7'
      have hc2 : ¬ sint.Z (W64 ((7 : Nat) : Int)) < sint.Z (W64 8 - W64 1) := by decide
      simp only [decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      imod dghostVar_update_halves true γ false false $$ Hg Hg2 with ⟨-, Hg2⟩
      imod dghostVar_persist γ _ true $$ Hg2 with Hg2
      ihave %Hshape := succList_shape ok lv ss $$ Hsuc
      wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS, fingS, ss, fings, lastf, pred, stab, tmr, true
        simp only [↓reduceIte]
        iframe Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2 Hfp Hpp Hsuc
        ipureintro
        exact ⟨hsl8, hfl, hlf0, hlf1, Hshape, by simp⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + 1, lv, W64 (j : Int)
      have hw1 : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
      rw [hw1]
      iframe
      ipureintro; omega
  · have hj8 : j = 8 := by omega
    subst hj8
    have hc : ¬ sint.Z (W64 ((8 : Nat) : Int)) < sint.Z vsl.len := by rw [hlen8]; decide
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end github_com.armon.go_chord

end Perennial
