/-
The proof of `(*bufio.Reader).ReadLine` (`Spec/bufio/Reader__ReadLine.lean`) over `ReadSlice`'s spec.
-/
module

public import Spec.bufio.Reader__ReadLine
public import Spec.bufio.Reader__ReadSlice

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.bufio.Assumptions]

set_option goose.wp.extras true

/-- A prefix `s[:hi]` of a slice, and the way back. -/
theorem bufio.ownSlice_prefix_acc (s : GoSlice) (hi : w64) (l1 l2 : List w8) (h : sint.Z hi = l1.length) :
    (s ↦* (l1 ++ l2) : IProp GF) ⊢ slice.slice s w8 (W64 0) hi ↦* l1 ∗
      (slice.slice s w8 (W64 0) hi ↦* l1 -∗ s ↦* (l1 ++ l2)) := by
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  have hh : sint.Z hi ≤ sint.Z s.len := by
    have h1 : (l1 ++ l2).length = (sint.Z s.len).toNat := Hl.1
    have h2 := Int.toNat_of_nonneg Hl.2
    rw [List.length_append] at h1; rw [← h2, ← h1]; omega
  have h0 : sint.Z (W64 0) = 0 := rfl
  have hn : sint.nat hi = l1.length := by
    show (sint.Z hi).toNat = _; rw [h]; exact Int.toNat_natCast _
  have hsub : subslice (sint.nat (W64 0)) (sint.nat hi) (l1 ++ l2) = l1 := by
    rw [hn, show sint.nat (W64 0) = 0 from rfl, subslice, List.take_left, List.drop_zero]
  have := bufio.ownSlice_sub_acc (GF := GF) (W64 0) hi s (DFrac.own 1) (l1 ++ l2) ⟨by omega, by omega, hh⟩
  rw [hsub] at this
  iapply this $$ H

/-- A line, or what was read of it, given with the reader's way back. -/
theorem bufio.ownBufReaderLent_prefix (br : Loc) (ri : GoInterfaceOk) (Pre : List w8 → Nat → Prop)
    (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF) (R l1 l2 : List w8) (line : GoSlice) (hi : w64)
    (h : sint.Z hi = l1.length) :
    bufio.ownBufReaderLent br ri Pre S E R (l1 ++ l2) line ⊢
      slice.slice line w8 (W64 0) hi ↦* l1 ∗
      (slice.slice line w8 (W64 0) hi ↦* l1 -∗ bufio.ownBufReader br ri Pre S E (R ++ (l1 ++ l2))) := by
  iintro H
  ihave ⟨Hl, Hb⟩ := bufio.ownBufReaderLent_line _ _ _ _ _ _ _ _ $$ H
  ihave ⟨Hl, Hb2⟩ := bufio.ownSlice_prefix_acc line hi l1 l2 h $$ Hl
  iframe Hl
  iintro Hl
  iapply Hb
  iapply Hb2 $$ Hl

theorem bufio.Reader.ReadLine.wp_proof
    (wp_ReadSlice : bufio.Reader.ReadSlice.spec (GF := GF) (hG := hG)) :
    bufio.Reader.ReadLine.spec (GF := GF) (hG := hG) := by
  intro br ri Pre S E R
  wp_start as Hown
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.bufio $$ [Hown]
  · iunfold bufio.ownBufReader, bufio.ownBufReaderE at Hown
    icases Hown with ⟨#Hpkg, -⟩
    iexact Hpkg
  ihave #Hbi := _root_.Perennial.bufio.bufioInit_access $$ Hpkg
  iunfold _root_.Perennial.bufio.bufioInit, errorsNewVar at Hbi
  icases Hbi with ⟨%xf, #Hfull, -⟩
  wp_auto
  wp_apply wp_ReadSlice $$ Hown as %line %err ⟨%l, Hlent, Hres⟩
  icases Hres with (%Hok | ⟨%Hbad, #Hev⟩)
  · obtain ⟨rfl, l0, rfl, hl0⟩ := Hok
    simp only [interface.mkOk]
    wp_auto
    ihave ⟨Hl, Hback⟩ := bufio.ownBufReaderLent_line _ _ _ _ _ _ _ _ $$ Hlent
    ihave %Hll := ownSlice_len _ _ _ $$ Hl
    have hlen : sint.Z line.len = l0.length + 1 := by
      have h1 : (l0 ++ [W8 10]).length = (sint.Z line.len).toNat := Hll.1
      have h2 := Int.toNat_of_nonneg Hll.2
      rw [← h2, ← h1]; simp
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hl
    have h0 : sint.Z (W64 0) = 0 := rfl
    have hm1 : sint.Z (line.len - W64 1) = l0.length := by word
    wp_if_destruct
    · exfalso; rw [Hif] at hlen; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (line.len - W64 1) ∧
      sint.Z (line.len - W64 1) < sint.Z line.len from ⟨by omega, by omega⟩))]
    wp_apply wp_load_slice_index line (sint.Z (line.len - W64 1)) (l0 ++ [W8 10]) _ (W8 10) (by omega) $$ [$Hl] as Hl
    · ipureintro; rw [hm1]; simp
    -- drop the end of the line
    have hw1 : sint.Z (W64 1) = 1 := rfl
    have hfin : ∀ (l : List w8) (hi : w64), sint.Z hi = l.length → l <+: l0 ++ [W8 10] → bufio.lineOf (l0 ++ [W8 10]) l →
        iprop(line ↦* (l0 ++ [W8 10]) ∗
          (line ↦* (l0 ++ [W8 10]) -∗ bufio.ownBufReader br ri Pre S E (R ++ (l0 ++ [W8 10])))) ⊢
        iprop(∃ raw l' : List w8, slice.slice line w8 (W64 0) hi ↦* l' ∗
          (slice.slice line w8 (W64 0) hi ↦* l' -∗ bufio.ownBufReader br ri Pre S E (R ++ raw)) ∗
          (⌜interface.nil = interface.nil ∧ false = false ∧ bufio.lineOf raw l'⌝ ∨
           ⌜interface.nil = interface.nil ∧ raw = l' ∧ W8 10 ∉ l' ∧ (false = false → l' ≠ [])⌝ ∨
           ⌜interface.nil ≠ interface.nil ∧ false = false ∧ raw = [] ∧ l' = []⌝ ∗ □ bufio.errE E R interface.nil)) := by
      intro l hi hh ⟨l2, h2⟩ hlo
      rw [← h2] at hlo ⊢
      iintro ⟨Hl, Hback⟩
      ihave ⟨Hl, Hb2⟩ := bufio.ownSlice_prefix_acc line hi l l2 hh $$ Hl
      iexists l ++ l2, l
      iframe Hl
      isplitl
      · iintro Hl
        iapply Hback
        iapply Hb2 $$ Hl
      · ileft; ipureintro; exact ⟨rfl, rfl, hlo⟩
    wp_if_destruct
    · -- the line is not empty
      obtain ⟨l1, c, rfl⟩ : ∃ l1 c, l0 = l1 ++ [c] := by
        rcases List.eq_nil_or_concat l0 with h | ⟨l1, c, h⟩
        · subst h; simp at hlen; omega
        · exact ⟨l1, c, by simpa using h⟩
      have hlen' : sint.Z line.len = l1.length + 2 := by rw [hlen, List.length_append, List.length_singleton]; omega
      have hm2 : sint.Z (line.len - W64 2) = l1.length := by word
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (line.len - W64 2) ∧
        sint.Z (line.len - W64 2) < sint.Z line.len from ⟨by omega, by omega⟩))]
      wp_apply wp_load_slice_index line (sint.Z (line.len - W64 2)) (l1 ++ [c] ++ [W8 10]) _ c (by omega) $$ [$Hl] as Hl
      · ipureintro; rw [hm2]; simp
      wp_if_destruct
      · -- "\r\n"
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (line.len - W64 2) ∧
          sint.Z (line.len - W64 2) ≤ sint.Z line.cap from ⟨by omega, by omega, by omega⟩))]
        wp_auto
        iapply HΦ
        iapply hfin l1 _ hm2 ⟨_, (List.append_assoc _ _ _).symm⟩
          ⟨fun h => hl0 (List.mem_append_left _ h), .inl (by simp)⟩
        iframe
      · -- "\n"
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (line.len - W64 1) ∧
          sint.Z (line.len - W64 1) ≤ sint.Z line.cap from ⟨by omega, by omega, by omega⟩))]
        wp_auto
        iapply HΦ
        iapply hfin (l1 ++ [c]) _ hm1 ⟨_, rfl⟩ ⟨hl0, .inr ⟨rfl, by simpa using Hif⟩⟩
        iframe
    · -- an empty line
      have hnil : l0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (line.len - W64 1) ∧
        sint.Z (line.len - W64 1) ≤ sint.Z line.cap from ⟨by omega, by omega, by omega⟩))]
      wp_auto
      iapply HΦ
      iapply hfin [] _ hm1 ⟨_, rfl⟩ ⟨hl0, .inr ⟨rfl, by simp⟩⟩
      iframe
  · obtain ⟨hne, hty0, hnm⟩ := Hbad
    rcases err with ei | _
    · simp only [interface.mkOk]
      wp_join (Q := fun v => iprop(⌜v = #(decide (ei = ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #xf⟩))⌝))
        at (App (Val (GoInstruction (Convert _ _))) _) as %hv
      · obtain ⟨ty, v⟩ := ei
        by_cases hty : ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
        · obtain ⟨x, hx⟩ := hty0 _ _ rfl hty
          simp only at hx
          subst hty hx
          simp only [↓reduceIte]
          wp_auto
          ipureintro
          by_cases hxx : x = xf
          · subst hxx; simp
          · have : ¬ (#x : val) = #xf := fun h => hxx (go.intoVal_inj h)
            simp [hxx, this]
        · simp only [hty, ↓reduceIte]
          wp_auto
          ipureintro
          simp [hty]
      rw [hv]
      wp_if_destruct
      · -- the buffer is full
        rcases List.eq_nil_or_concat l with hl | ⟨l1, c, hl⟩
        · subst hl
          ihave ⟨Hl, Hback⟩ := bufio.ownBufReaderLent_line _ _ _ _ _ _ _ _ $$ Hlent
          ihave %Hll := ownSlice_len _ _ _ $$ Hl
          have hlen : line.len = W64 0 := by have := Hll.1; have := Hll.2; simp at *; word
          wp_if_destruct
          · exfalso; rw [hlen] at Hif; exact absurd Hif (by decide)
          iapply HΦ
          iexists [], []
          iframe Hl Hback
          iright; ileft; ipureintro
          exact ⟨rfl, rfl, by simp, by simp⟩
        · rw [List.concat_eq_append] at hl
          subst hl
          iunfold bufio.ownBufReaderLent at Hlent
          icases Hlent with ⟨-, #Hrd, %buf, %r, %w, %lb, %lrs, %perr, %pre, %pend, %post, HS, Hb, Hl, Hback, %h, #Hpu, #Herr⟩
          ihave %Hll := ownSlice_len _ _ _ $$ Hl
          ihave %Hwf := ownSlice_wf _ _ _ $$ Hl
          have hlen : sint.Z line.len = l1.length + 1 := by
            have h1 : (l1 ++ [c]).length = (sint.Z line.len).toNat := Hll.1
            have h2 := Int.toNat_of_nonneg Hll.2
            rw [← h2, ← h1]; simp
          have h0 : sint.Z (W64 0) = 0 := rfl
          have hm1 : sint.Z (line.len - W64 1) = l1.length := by word
          obtain ⟨hr, hw, hpos, hpt⟩ := h
          rw [List.length_append, List.length_singleton] at hr hw
          wp_if_destruct
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (line.len - W64 1) ∧
              sint.Z (line.len - W64 1) < sint.Z line.len from ⟨by omega, by omega⟩))]
            wp_apply wp_load_slice_index line (sint.Z (line.len - W64 1)) (l1 ++ [c]) _ c (by omega) $$ [$Hl] as Hl
            · ipureintro; rw [hm1]; simp
            wp_if_destruct
            · -- the "\r" is put back
              wp_if_destruct
              · exfalso; rw [h0] at hr; omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 0) ∧
                sint.Z (W64 0) ≤ sint.Z (line.len - W64 1) ∧ sint.Z (line.len - W64 1) ≤ sint.Z line.cap from
                ⟨by omega, by omega, by omega⟩))]
              wp_auto
              ihave ⟨Hl, Hb2⟩ := bufio.ownSlice_prefix_acc line _ l1 [W8 13] hm1 $$ Hl
              iapply HΦ
              iexists l1, l1
              iframe Hl
              isplitl
              · iintro Hl
                ihave Hl := Hb2 $$ Hl
                ihave Hbuf := Hback $$ Hl
                unfold bufio.ownBufReader bufio.ownBufReaderE bufio.readerRep
                iframe Hpkg Hrd
                iexists [W8 13] ++ pend, perr
                rw [show R ++ l1 ++ ([W8 13] ++ pend) = R ++ (l1 ++ [W8 13]) ++ pend by simp only [List.append_assoc]]
                iframe HS
                iexists buf, r - W64 1, w, lb, lrs, pre ++ l1, post
                rw [show pre ++ l1 ++ ([W8 13] ++ pend) ++ post = pre ++ (l1 ++ [W8 13]) ++ pend ++ post by
                  simp only [List.append_assoc]]
                iframe Hb Hbuf Hpu Herr
                ipureintro
                refine ⟨?_, ?_, hpos, trivial, hpt⟩
                · rw [List.length_append]; word
                · simp only [List.length_append, List.length_singleton]; omega
              · iright; ileft; ipureintro
                exact ⟨rfl, rfl, fun h => hnm (List.mem_append_left _ h), by simp⟩
            · iapply HΦ
              iexists l1 ++ [c], l1 ++ [c]
              iframe Hl
              isplitl
              · iintro Hl
                ihave Hbuf := Hback $$ Hl
                unfold bufio.ownBufReader bufio.ownBufReaderE bufio.readerRep
                iframe Hpkg Hrd
                iexists pend, perr
                iframe HS
                iexists buf, r, w, lb, lrs, pre ++ (l1 ++ [c]), post
                iframe Hb Hbuf Hpu Herr
                ipureintro
                refine ⟨?_, ?_, hpos, trivial, hpt⟩ <;>
                  simp only [List.length_append, List.length_singleton] <;> omega
              · iright; ileft; ipureintro
                exact ⟨rfl, rfl, hnm, by simp⟩
          · exfalso; omega
      · -- another error
        ihave #Hev' : (□ bufio.errE E (R ++ l) (interface.ok ei) : IProp GF) $$ []
        · icases Hev with (H | H)
          · imodintro; iexact H
          · ihave %heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hfull H
            exfalso; cases heq; exact Hif rfl
        rcases List.eq_nil_or_concat l with hl | ⟨l1, c, hl⟩
        · subst hl
          ihave ⟨Hl, Hback⟩ := bufio.ownBufReaderLent_line _ _ _ _ _ _ _ _ $$ Hlent
          ihave %Hll := ownSlice_len _ _ _ $$ Hl
          have hlen : line.len = W64 0 := by have := Hll.1; have := Hll.2; simp at *; word
          wp_if_destruct
          · iapply HΦ
            iexists [], []
            rw [List.append_nil]
            ihave Hrdr := Hback $$ Hl
            isplitr
            · iapply ownSlice_nil
            isplitl
            · iintro -; iexact Hrdr
            iright; iright
            isplitr
            · ipureintro; exact ⟨hne, rfl, rfl, rfl⟩
            · iexact Hev'
          · exact absurd hlen (by assumption)
        · rw [List.concat_eq_append] at hl
          subst hl
          ihave ⟨Hl, Hback⟩ := bufio.ownBufReaderLent_line _ _ _ _ _ _ _ _ $$ Hlent
          ihave %Hll := ownSlice_len _ _ _ $$ Hl
          ihave %Hwf := ownSlice_wf _ _ _ $$ Hl
          have hlen : sint.Z line.len = l1.length + 1 := by
            have h1 : (l1 ++ [c]).length = (sint.Z line.len).toNat := Hll.1
            have h2 := Int.toNat_of_nonneg Hll.2
            rw [← h2, ← h1]; simp
          have h0 : sint.Z (W64 0) = 0 := rfl
          have hm1 : sint.Z (line.len - W64 1) = l1.length := by word
          wp_if_destruct
          · exfalso; rw [show line.len = W64 0 by assumption] at hlen; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (line.len - W64 1) ∧
            sint.Z (line.len - W64 1) < sint.Z line.len from ⟨by omega, by omega⟩))]
          wp_apply wp_load_slice_index line (sint.Z (line.len - W64 1)) (l1 ++ [c]) _ c (by omega) $$ [$Hl] as Hl
          · ipureintro; rw [hm1]; simp
          wp_if_destruct
          · exact absurd (by simp) hnm
          iapply HΦ
          iexists l1 ++ [c], l1 ++ [c]
          iframe Hl Hback
          iright; ileft; ipureintro
          exact ⟨rfl, rfl, hnm, by simp⟩
    · exact absurd rfl hne

end proof

end EtcdGrove
end Perennial
