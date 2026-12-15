/- Lean-first (no Rocq counterpart).

The proof of `localVnode.SkipSuccessor.spec`: under `vn.mu` (`vnLockInv`), if the first successor
names `s` (by `Vnode.String`), the successors shift left by one and the last known one is cleared
(`knownSuccessors`): the shape `succShape` is kept (`SuccLemmas`); the delegate is nil
(`Ring.invokeDelegate`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.localVnode__SkipSuccessor
public import Chord.Spec.github_com.armon.go_chord.Ring__invokeDelegate
public import Chord.Spec.github_com.armon.go_chord.Vnode__String
public import Chord.Spec.github_com.armon.go_chord.localVnode__knownSuccessors
import Chord.Proof.github_com.armon.go_chord.SuccLemmas
import Chord.Proof.github_com.armon.go_chord.SuccList
import Chord.Proof.github_com.armon.go_chord.SuccInsert
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
import all Chord.Proof.github_com.armon.go_chord.Api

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

/-- Nil or `ok` entries, of a list whose entries are nil or entries of `L`. -/
theorem optVnodes_sub (ok : VnodeV → Prop) (L L' : List Loc) (h : ∀ x ∈ L', x = null ∨ x ∈ L) :
    ([∗list] p ∈ L, optVnodePtr (GF := GF) ok p) ⊢ [∗list] p ∈ L', optVnodePtr (GF := GF) ok p := by
  iintro #H
  iapply (BigSepL.bigSepL_forall_elim (PROP := IProp GF) (Φ := fun _ p => optVnodePtr (GF := GF) ok p))
  iintro %k %x %hk
  rcases h x (List.mem_of_getElem? hk) with hx | hx
  · subst hx; iunfold optVnodePtr; ileft; ipureintro; rfl
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hi) $$ H

theorem localVnode.SkipSuccessor.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_String : Vnode.String.spec (GF := GF) (hG := hG))
    (wp_invokeDelegate : Ring.invokeDelegate.spec (GF := GF) (hG := hG))
    (wp_knownSuccessors : localVnode.knownSuccessors.spec (GF := GF) (hG := hG)) :
    localVnode.SkipSuccessor.spec (GF := GF) (hG := hG) := by
  intro ok lv p
  wp_start as ⟨#Hcore, #Hp⟩
  ihave #Hcore' := Hcore
  unfold isVnodeCore vnLocal vnLocalG
  icases Hcore' with ⟨%r, ⟨%γ, #Hvp, #Hring, #Hmu⟩, #Hsh⟩
  ihave #Hsh' := Hsh
  unfold isRingShared isRingSharedAt isLocalTr isTCPOut
  icases Hsh' with ⟨%lt, %t, %cfg, %cv, #Hcfg, -, -, -, -, %lm, -, -, ⟨%sock, %tmo, %mi, -, -, -, -, -, -, %Hsmall⟩, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_if_destruct
  · iapply HΦ; itrivial
  iunfold optVnodePtr at Hp
  icases Hp with (%Hpn | #Hpv)
  · exact absurd Hpn Hif
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [$Hmu] as ⟨Hlk, Hinv⟩
  iunfold vnLockInv at Hinv
  icases Hinv with ⟨%succS, %fingS, %succs, %fings, %lastf, %pred, %stab, %tmr, %started,
    Hsf, Hss, Hff, Hfs, Hlf, Hpr, Hst, Htm, Hg2, %Hinvp, #Hsp, #Hfp, #Hpp⟩
  ihave #Hspo := succList_opt ok lv succs $$ Hsp
  obtain ⟨p0, hp0⟩ : ∃ p0, succs[0]? = some p0 := by
    cases succs with
    | nil => simp at Hinvp
    | cons x _ => exact ⟨x, rfl⟩
  ihave %Hlen := ownSlice_len $$ Hss
  have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z succS.len := by
    have := Hinvp.1; constructor <;> word
  ihave #Hp0 : optVnodePtr ok p0 $$ []
  · iapply (BigSepL.bigSepL_lookup (Φ := fun _ p => optVnodePtr (GF := GF) ok p) hp0) $$ Hspo
  (try wp_auto)
  simp only [hb0, _root_.and_self, ↓reduceIte]
  wp_apply wp_load_slice_index succS (sint.Z (W64 0)) succs _ p0 hb0.1 $$ [Hss] as Hss
  · iframe Hss; ipureintro; simpa using hp0
  (try wp_auto)
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(∃ b : Bool, ⌜v = #b ∧ (b = true → p0 ≠ null)⌝ ∗
      old_ptr ↦ p0 ∗ s_ptr ↦ p))) $$ [old s]
  · ihave #Hpp' := Hp0
    iunfold optVnodePtr at Hpp'
    icases Hpp' with (%Hn | #Hpv')
    · subst Hn
      wp_auto
      iexists false
      iframe
      ipureintro; simp
    iunfold vnodePtr at Hpv'
    icases Hpv' with ⟨%v1, %id1, %Hnn1, #Hv1, #Hid1, %Hok1⟩
    ihave #Hpv2 := Hpv
    iunfold vnodePtr at Hpv2
    icases Hpv2 with ⟨%v2, %id2, %Hnn2, #Hv2, #Hid2, %Hok2⟩
    have h1 := (Hsmall _ Hok1).1
    have h2 := (Hsmall _ Hok2).1
    simp only at h1 h2
    wp_if_destruct
    · iexists false; iframe; ipureintro; simp
    · wp_apply (wp_String p0 v1 id1 (by omega)) as %s1 -
      · iframe Hv1 Hid1
      wp_apply (wp_String p v2 id2 (by omega)) as %s2 -
      · iframe Hv2 Hid2
      iexists (decide (s1 = s2))
      iframe
      ipureintro; exact ⟨rfl, fun _ => Hnn1⟩
  iintro %v ⟨%b, ⟨%Hv, %Hbn⟩, old, s⟩
  subst Hv
  cases b
  · wp_auto
    wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
    · iframe Hmu Hlk
      inext
      iunfold vnLockInv
      iexists succS, fingS, succs, fings, lastf, pred, stab, tmr, started
      iframe
      isplitr
      · ipureintro; exact Hinvp
      iframe Hsp Hfp Hpp
    (try wp_auto)
    iapply HΦ; itrivial
  have hp0n := Hbn rfl
  wp_auto
  wp_apply wp_knownSuccessors lv succS succs (DFrac.own 1) (DFrac.own 1) $$ [Hsf Hss] as ⟨Hsf, Hss⟩
  · iframe Hsf Hss
  ihave %Hwf := ownSlice_wf $$ Hss
  have h8 : sint.Z succS.len = 8 := by have := Hinvp.1; word
  have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z succS.len ∧ sint.Z succS.len ≤ sint.Z succS.cap := by
    refine ⟨by word, by word, Hwf.2⟩
  have hb2 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z succS.len ∧ sint.Z succS.len ≤ sint.Z succS.cap := by
    refine ⟨by word, by word, Hwf.2⟩
  (try wp_auto)
  simp only [hb1, _root_.and_self, ↓reduceIte]
  (try wp_auto)
  simp only [hb2, _root_.and_self, ↓reduceIte]
  (try wp_auto)
  wp_apply (wp_slice_copy_within succS succs (W64 0) succS.len (W64 1) succS.len
    ⟨hb1.1, hb1.2.1, Int.le_refl _⟩ ⟨hb2.1, hb2.2.1, Int.le_refl _⟩) $$ [Hss] as %cn ⟨-, Hss⟩
  · iexact Hss
  have hn : sint.nat succS.len = 8 := by have := Hinvp.1; word
  have hl : List.take 0 succs ++ (List.take (sint.nat succS.len - 0) (subslice 1 (sint.nat succS.len) succs) ++
      List.drop (sint.nat succS.len - 1) (subslice 0 (sint.nat succS.len) succs)) ++
      List.drop (sint.nat succS.len) succs = succs.drop 1 ++ succs.drop 7 := by
    rw [hn, subslice_to_end _ _ _ (by omega), subslice_to_end _ _ _ (by omega)]
    have h8 := Hinvp.1
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, List.drop_zero,
      List.drop_eq_nil_of_le (show succs.length ≤ 8 by omega), List.append_nil]
    rw [List.take_of_length_le (by simp; omega)]
  rw [hl]
  -- the shape: non-nils `a` (the first one `p0`) then nils `b`
  rcases Hinvp.2.2.2.2.1 with hh | ⟨a, b, hab, ha, hb⟩
  · exfalso
    have : succs.head? = some p0 := by rw [List.head?_eq_getElem?]; exact hp0
    rw [hh] at this
    exact hp0n (Option.some.inj this).symm
  have hne : a ≠ [] := by
    rintro rfl
    simp only [List.nil_append] at hab
    subst hab
    exact hp0n (hb _ (List.mem_of_getElem? hp0))
  have hk := knownOf_split a b ha hb
  have hlen8 : (a ++ b).length = 8 := hab ▸ Hinvp.1
  have hal : 1 ≤ a.length ∧ a.length ≤ 8 := by
    constructor
    · cases a with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    · simp at hlen8; omega
  obtain ⟨t, ht, htn, htl⟩ := skip_shape a b hb hlen8 hne
  rw [hab] at Hinvp hp0 ⊢
  rw [hk]
  have hidx : 0 ≤ sint.Z (W64 (a.length : Int) - W64 1) ∧
      sint.Z (W64 (a.length : Int) - W64 1) < sint.Z succS.len := by
    have := hn; constructor <;> word
  simp only [hidx, _root_.and_self, ↓reduceIte]
  wp_apply (wp_store_slice_index succS (sint.Z (W64 (a.length : Int) - W64 1))
    ((a ++ b).drop 1 ++ (a ++ b).drop 7) null) $$ [Hss] as Hss
  · iframe Hss; ipureintro
    constructor
    · exact hidx.1
    · have hL : (List.drop 1 (a ++ b) ++ List.drop 7 (a ++ b)).length = 8 := by
        simp only [List.length_append, List.length_drop] at hlen8 ⊢; omega
      rw [hL]
      have h := hidx.2
      rw [h8] at h
      push_cast
      omega
  have hti : (sint.Z (W64 (a.length : Int) - W64 1)).toNat = a.length - 1 := by word
  rw [hti, ht]
  (try wp_auto)
  wp_apply wp_Unlock _ _ (vnLockInv (GF := GF) ok lv γ) $$ [Hlk Hsf Hss Hff Hfs Hlf Hpr Hst Htm Hg2]
  · iframe Hmu Hlk
    inext
    iunfold vnLockInv
    iexists succS, fingS, (a.drop 1 ++ t), fings, lastf, pred, stab, tmr, started
    iframe
    isplitr
    · ipureintro
      refine ⟨htl, Hinvp.2.1, Hinvp.2.2.1, Hinvp.2.2.2.1, ?_, ?_⟩
      · right
        exact ⟨a.drop 1, t, rfl, fun p hp => ha p (List.mem_of_mem_drop hp), htn⟩
      · intro hs
        exfalso
        exact hp0n (Hinvp.2.2.2.2.2 hs p0 (List.mem_of_getElem? hp0))
    iframe Hfp Hpp
    have htr : t = List.replicate t.length null := List.eq_replicate_iff.2 ⟨rfl, htn⟩
    have hbr : b ++ [null] = List.replicate (b.length + 1) null := by
      refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with h | h
      · exact hb x h
      · simpa using h
    have htl' : t.length = b.length + 1 := by
      simp only [List.length_append, List.length_drop] at htl hlen8; omega
    have hT : a.drop 1 ++ t = (a ++ b).drop 1 ++ [null] := by
      rw [List.drop_append_of_le_length (by omega), List.append_assoc, hbr, htr, htl']
    rw [hT]
    iapply (succList_dropFirst ok lv (a ++ b) p0 ?_ hp0n) $$ Hsp
    rw [List.head?_eq_getElem?]; exact hp0
  (try wp_auto)
  wp_apply wp_invokeDelegate ok r as %c -
  · unfold isRingShared isRingSharedAt isLocalTr isTCPOut
    iexact Hsh
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end github_com.armon.go_chord

end Perennial
