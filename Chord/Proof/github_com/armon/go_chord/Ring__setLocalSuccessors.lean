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
    (wp_min : min.spec (GF := GF) (hG := hG)) :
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
    wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [] as ⟨Hlk, Hinv⟩
    · iframe Hmu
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
    ihave HJ : (∃ (m : Nat) (ws : List Loc), "i" ∷ i_ptr ↦ W64 (m : Int) ∗
        "Hss" ∷ succS ↦* (ws ++ List.replicate (8 - m) null) ∗
        "#Hws" ∷ ([∗list] p ∈ ws, vnodePtr ok p) ∗
        "%Hm" ∷ ⌜ws.length = m ∧ m ≤ 7 ∧ ∀ p ∈ ws, p ≠ null⌝ : IProp GF) $$ [i Hss]
    · iexists (0 : Nat), ([] : List Loc)
      rw [show ([] : List Loc) ++ List.replicate (8 - 0) null = List.replicate 8 null from rfl]
      iframe i Hss
      isplitr
      · iapply BigSepL.bigSepL_nil.2; iempintro
      · ipureintro; simp
    wp_for HJ
    obtain ⟨hwl, hm7, hwn⟩ := Hm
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
      ihave %Hssl := ownSlice_len $$ Hss
      have hsl8 : (ws ++ List.replicate (8 - m) null).length = 8 := by
        simp only [List.length_append, List.length_replicate]; omega
      have hmb : 0 ≤ sint.Z (W64 (m : Int)) ∧ sint.Z (W64 (m : Int)) < sint.Z succS.len := by
        have := Hssl.1; have := Hssl.2; constructor <;> word
      simp only [hmb, _root_.and_self, ↓reduceIte]
      wp_apply (wp_store_slice_index succS (sint.Z (W64 (m : Int))) _
        (lv2.[localVnode, go!"Vnode"])) $$ [Hss] as Hss
      · iframe Hss; ipureintro; constructor <;> word
      have hset : (ws ++ List.replicate (8 - m) null).set (sint.Z (W64 (m : Int))).toNat
            (lv2.[localVnode, go!"Vnode"]) =
          (ws ++ [lv2.[localVnode, go!"Vnode"]]) ++ List.replicate (8 - (m + 1)) null := by
        have hmn : (sint.Z (W64 (m : Int))).toNat = m := by word
        rw [hmn, show 8 - m = (8 - (m + 1)) + 1 by omega, List.replicate_succ,
          List.set_append_right _ _ (by omega)]
        simp [hwl]
      rw [hset]
      ihave %Hnn2 : ⌜lv2.[localVnode, go!"Vnode"] ≠ null⌝ $$ [Hvp2]
      · iunfold vnodePtr at Hvp2
        icases Hvp2 with ⟨%v, %id, %h, -⟩
        ipureintro; exact h
      wp_for_post
      iframe
      iexists m + 1, ws ++ [lv2.[localVnode, go!"Vnode"]]
      have hw1 : W64 (m : Int) + W64 1 = W64 ((m + 1 : Nat) : Int) := by word
      rw [hw1]
      iframe i Hss
      isplitr
      · iapply BigSepL.bigSepL_snoc.2
        iframe Hws Hvp2
      · ipureintro
        refine ⟨by simp [hwl], by omega, ?_⟩
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hwn p hp
        · simp only [List.mem_singleton] at hp; subst hp; exact Hnn2
    · have hm7' : m = 7 := by omega
      subst hm7'
      have hc2 : ¬ sint.Z (W64 ((7 : Nat) : Int)) < sint.Z (W64 8 - W64 1) := by decide
      simp only [decide_eq_false hc2, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      imod dghostVar_update_halves true γ false false $$ Hg Hg2 with ⟨-, Hg2⟩
      imod dghostVar_persist γ _ true $$ Hg2 with Hg2
      rw [show 8 - 7 = 1 from rfl, show List.replicate 1 null = [null] from rfl]
      wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
      · iframe Hmu Hlk
        inext
        iunfold vnLockInv
        iexists succS, fingS, ws ++ [null], fings, lastf, pred, stab, tmr, true
        simp only [↓reduceIte]
        iframe Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2 Hfp Hpp
        isplitr
        · ipureintro
          refine ⟨by simp [hwl], hfl, hlf0, hlf1, Or.inr ⟨ws, [null], rfl, hwn, by simp⟩, by simp⟩
        iapply BigSepL.bigSepL_snoc.2
        isplitl
        · iapply (BigSepL.bigSepL_mono_of_forall (Φ := fun _ p => vnodePtr (GF := GF) ok p)
            (Ψ := fun _ p => optVnodePtr (GF := GF) ok p) (l := ws)
            (fun {_ _} => by unfold optVnodePtr; exact or_intro_r)) $$ Hws
        · iunfold optVnodePtr; ileft; ipureintro; rfl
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
