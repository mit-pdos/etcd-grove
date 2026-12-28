/-
The proof of `(*bufio.Reader).fill` with bytes buffered (`Spec/bufio/Reader__fillOk.lean`).
-/
module

public import Spec.bufio.Reader__fillOk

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

theorem bufio.Reader.fill.wp_proofOk : bufio.Reader.fill.specOk (GF := GF) (hG := hG) := by
  intro br ri Pre S E R pend N
  wp_start as ⟨#Hrd, HI, Hrep, %Hlt⟩
  iunfold bufio.readerRep at Hrep
  icases Hrep with ⟨%buf, %r, %w, %lb, %lrs, %pre, %post, Hb, Hbuf, %Hrw, #Hpu, -⟩
  obtain ⟨Hr, Hw, Hpos, HN, -⟩ := Hrw
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbuf
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hbuf
  have hl : ((pre ++ pend ++ post).length : Int) = sint.Z buf.len := by
    rw [Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
  have h63 : sint.Z buf.len < 2 ^ 63 := by word
  have hl' := hl
  have HN' := HN
  simp only [List.length_append] at hl' HN'
  have hpz : sint.Z (W64 pend.length) = pend.length := bufio.sint_Z_W64_length (by omega)
  wp_auto
  wp_join iprop(∃ rest : List w8, b_ptr ↦ br ∗
      br ↦ _root_.Perennial.bufio.Reader.mk buf (interface.ok ri) (W64 0) (W64 pend.length) interface.nil lb lrs ∗
      buf ↦* (pend ++ rest) ∗ ⌜(pend ++ rest).length = N⌝) with [b Hb Hbuf] as ⟨%rest, b, Hb, Hbuf, %Hrest⟩
  · -- `r > 0`: slide the buffered bytes to the front
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z w ∧ sint.Z w ≤ sint.Z buf.cap from
      ⟨by omega, by omega, by omega⟩))]
    wp_auto
    have hcp := wp_slice_copy_within (GF := GF) (V := w8) (st := go.SliceType go.byte) (s := .NotStuck) (E := ⊤) buf (pre ++ pend ++ post)
      (W64 0) buf.len r w
      ⟨by decide, Hlen.2, by omega⟩ ⟨by omega, by omega, by omega⟩
    rw [← slice_slice_trivial (V := w8)] at hcp
    wp_apply hcp $$ Hbuf as %m ⟨-, Hbuf⟩
    have hrn : sint.nat r = pre.length := by word
    have hwn : sint.nat w = pre.length + pend.length := by word
    have hbn : sint.nat buf.len = (pre ++ pend ++ post).length := Hlen.1.symm
    have hsub : subslice (sint.nat r) (sint.nat w) (pre ++ pend ++ post) = pend := by
      rw [hrn, hwn, subslice, ← List.length_append, List.take_left, List.drop_left]
    have hw0 : w - r = W64 pend.length := by word
    rw [hsub, hrn, hwn, hbn, List.take_zero, List.nil_append, Nat.sub_zero, List.drop_length, List.append_nil,
      Nat.add_sub_cancel_left, List.take_of_length_le (by simp only [List.length_append]; omega)]
    rw [hw0]
    wp_join_done
    iexists _
    iframe b Hb Hbuf
    ipureintro
    simp only [List.length_append, List.length_drop, subslice, List.length_take]
    omega
  · -- `r = 0`
    have hr0 : r = W64 0 := by word
    have hp0 : pre = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hr0] at Hr; have : sint.Z (W64 0) = 0 := rfl; omega
    subst hp0
    have hw0 : w = W64 pend.length := by simp at Hw; exact bufio.w64_of_sintZ Hw
    subst hr0 hw0
    iexists post
    rw [List.nil_append]
    iframe b Hb Hbuf
    ipureintro; simpa using HN
  wp_if_destruct
  · exfalso; omega
  rw [HN]
  ihave #Hio := bufio.io_init_of_bufio $$ Hpkg
  ihave ⟨%enp, #Henp, %Hnp⟩ := bufio.errNoProgress_init $$ Hio
  ihave HL : (∃ (i : w64) (rest : List w8), "i" ∷ i_ptr ↦ i ∗ "HI" ∷ S (R ++ pend) ∗
      "Hb" ∷ br ↦ _root_.Perennial.bufio.Reader.mk buf (interface.ok ri) (W64 0) (W64 pend.length) interface.nil lb lrs ∗
      "Hbuf" ∷ buf ↦* (pend ++ rest) ∗ "%Hrest" ∷ ⌜(pend ++ rest).length = N⌝ : IProp GF) $$ [i Hb Hbuf HI]
  · iexists _, rest; iframe; ipureintro; exact Hrest
  clear Hrest rest
  wp_for HL
  have Hrest' := Hrest
  simp only [List.length_append] at Hrest'
  have h0 : sint.Z (W64 0) = 0 := rfl
  wp_if_destruct
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (W64 pend.length) ∧
      sint.Z (W64 pend.length) ≤ sint.Z buf.len ∧ sint.Z buf.len ≤ sint.Z buf.cap from ⟨by omega, by omega, Hwf.2⟩))]
    ihave ⟨-, Hsl, Hback⟩ := bufio.suffix_acc buf (W64 pend.length) pend rest hpz $$ Hbuf
    ihave ⟨HI, %hPre⟩ := bufio.preUpTo_at S Pre _ (R ++ pend) $$ Hpu HI
    wp_auto
    wp_apply _root_.Perennial.io.wp_reader_Read ri Pre S E (R ++ pend) _ rest
      (hPre rest.length (by omega) (by omega)) $$ [$Hrd $HI $Hsl]
      as %n %err ⟨%data, %Hd, Hsl, HI, #Herr, %Hty⟩
    obtain ⟨hn, hdl0⟩ := Hd
    ihave Hbuf := Hback $$ %(data ++ rest.drop data.length) %(by simp; omega) Hsl
    rw [List.append_assoc]
    wp_if_destruct
    · exfalso; omega
    have hw : sint.Z (W64 pend.length + n) = pend.length + data.length := by word
    ihave #Herr' := bufio.errAt_errE E _ err $$ Herr
    have hlen2 : (([] : List w8) ++ (pend ++ data) ++ rest.drop data.length).length = N := by
      simp only [List.nil_append, List.length_append, List.length_drop]; omega
    rcases err with ei | _
    · -- an error: keep it pending, return
      wp_auto
      wp_for_post
      iapply HΦ
      iexists data, interface.ok ei
      iframe HI
      isplitr
      · ipureintro; right; simp
      unfold bufio.readerRep
      iexists buf, W64 0, W64 pend.length + n, lb, lrs, [], rest.drop data.length
      rw [hlen2]
      rw [List.nil_append, List.append_assoc]
      iframe Hb Hbuf Hpu Herr'
      ipureintro
      exact ⟨h0, by rw [hw]; simp, by omega, rfl, Hty⟩
    · wp_auto
      wp_if_destruct
      · -- a byte read: return
        wp_for_post
        iapply HΦ
        iexists data, interface.nil
        iframe HI
        isplitr
        · ipureintro; left; intro h; subst h; simp at hn; omega
        unfold bufio.readerRep
        iexists buf, W64 0, W64 pend.length + n, lb, lrs, [], rest.drop data.length
        rw [hlen2]
        rw [List.nil_append, List.append_assoc]
        iframe Hb Hbuf Hpu Herr'
        ipureintro
        exact ⟨h0, by rw [hw]; simp, by omega, rfl, Hty⟩
      · -- nothing read: try again
        have hd : data = [] := by
          apply List.eq_nil_of_length_eq_zero; omega
        subst hd
        have hn0 : n = W64 0 := by simp at hn; word
        subst hn0
        wp_for_post
        rw [show W64 pend.length + W64 0 = W64 pend.length by word]
        simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
        iframe
        iexists _, rest
        iframe
        ipureintro; exact Hrest
  · -- 100 empty reads: `io.ErrNoProgress`
    (try wp_auto)
    iapply HΦ
    iexists [], enp
    rw [List.append_nil]
    iframe HI
    isplitr
    · ipureintro; right; exact Hnp.2
    unfold bufio.readerRep
    iexists buf, W64 0, W64 pend.length, lb, lrs, [], rest
    rw [List.nil_append, Hrest]
    iframe Hb Hbuf Hpu
    isplitr
    · ipureintro
      exact ⟨h0, by rw [hpz]; simp, by omega, rfl, Hnp.1⟩
    unfold _root_.Perennial.io.errAt bufio.errE
    iright; imodintro; iright; iexact Henp

end proof

end EtcdGrove
end Perennial
