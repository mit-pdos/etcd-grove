/-
The proof of `(*bufio.Reader).ReadSlice` (`Spec/bufio/Reader__ReadSlice.lean`): the bytes scanned so far hold no
delimiter; each round searches the rest of what is buffered, then fills.
-/
module

public import Spec.bufio.Reader__ReadSlice
public import Spec.bufio.Reader__fillOk
public import Perennial.Spec.bytes.IndexByte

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

/-- `bufio` initialized `bytes`. -/
theorem bufio.bytes_init_of_bufio :
    isPkgInit (PROP := IProp GF) pkg_id.bufio ⊢ isPkgInit (PROP := IProp GF) pkg_id.bytes := by
  refine (isPkgInit_unfold_deps (PROP := IProp GF) pkg_id.bufio).trans ?_
  show iprop(isPkgInit pkg_id.bytes ∗ isPkgInit pkg_id.errors ∗ isPkgInit pkg_id.io ∗
    isPkgInit pkg_id.strings ∗ True) ⊢ _
  iintro ⟨H, -⟩
  iexact H

/-- What a search of the bytes past the `k` scanned ones finds. -/
theorem bufio.indexByte_rest (pend : List w8) (k : Nat) (c : w8) (hk : k ≤ pend.length) (h : c ∉ pend.take k) :
    (∃ i l0 rest, internal.bytealg.indexByte (pend.drop k) c = (i : Nat) ∧ pend = l0 ++ [c] ++ rest ∧ c ∉ l0 ∧
      l0.length = k + i) ∨
    (internal.bytealg.indexByte (pend.drop k) c = -1 ∧ c ∉ pend) := by
  by_cases hc : c ∈ pend.drop k
  · left
    obtain ⟨a, b, hab, ha⟩ := List.eq_append_cons_of_mem hc
    refine ⟨a.length, pend.take k ++ a, b, ?_, ?_, ?_, ?_⟩
    · apply internal.bytealg.indexByte_eq_of
      · rw [hab]; simp
      · intro j hj h'
        rw [hab, List.getElem?_append_left hj] at h'
        exact ha (List.mem_of_getElem? h')
    · conv => lhs; rw [← List.take_append_drop k pend, hab]
      simp
    · rw [List.mem_append]; exact fun h' => h'.elim h ha
    · rw [List.length_append, List.length_take]; omega
  · right
    refine ⟨internal.bytealg.indexByte_eq_neg _ _ fun j hj => hc (List.mem_of_getElem? hj), fun hm => ?_⟩
    rw [← List.take_append_drop k pend, List.mem_append] at hm
    exact hm.elim h hc

theorem bufio.Reader.ReadSlice.wp_proof
    (wp_IndexByte : bytes.IndexByte.spec (GF := GF) (hG := hG))
    (wp_fill : bufio.Reader.fill.specOk (GF := GF) (hG := hG)) :
    bufio.Reader.ReadSlice.spec (GF := GF) (hG := hG) := by
  intro br ri Pre S E R delim
  wp_start as Hown
  iunfold bufio.ownBufReader, bufio.ownBufReaderE at Hown
  icases Hown with ⟨#Hpkg, #Hrd, %pend, %perr, HI, Hrep⟩
  iunfold bufio.readerRep at Hrep
  icases Hrep with ⟨%buf, %r, %w, %lb, %lrs, %pre, %post, Hb, Hbuf, %Hrw, #Hpu, #Herr⟩
  ihave #Hbytes := bufio.bytes_init_of_bufio $$ Hpkg
  ihave #Hbi := _root_.Perennial.bufio.bufioInit_access $$ Hpkg
  iunfold _root_.Perennial.bufio.bufioInit, errorsNewVar at Hbi
  icases Hbi with ⟨%xf, #Hfull, -⟩
  wp_auto
  wp_join iprop(∃ (l : List w8) (ln : GoSlice) (e : GoInterface), line_ptr ↦ ln ∗ err_ptr ↦ e ∗ b_ptr ↦ br ∗
      bufio.ownBufReaderLent br ri Pre S E R l ln ∗
      (⌜e = interface.nil ∧ ∃ l0, l = l0 ++ [delim] ∧ delim ∉ l0⌝ ∨
       ⌜e ≠ interface.nil ∧ _root_.Perennial.io.ptrTyped e ∧ delim ∉ l⌝ ∗
        □ (bufio.errE E (R ++ l) e ∨ globalAddr _root_.Perennial.bufio.ErrBufferFull ↦□ e))) at next with [line err b delim s HI Hb Hbuf]
      as ⟨%l, %ln, %e, line, err, b, Hlent, Hres⟩
  · ihave HL : (∃ (s : w64) (pend : List w8) (perr : GoInterface), "s" ∷ s_ptr ↦ s ∗ "HI" ∷ S (R ++ pend) ∗
        "Hrep" ∷ bufio.readerRep br ri Pre S (bufio.errE E) (fun _ => True) R pend perr ∗
        "%Hs" ∷ ⌜0 ≤ sint.Z s ∧ sint.Z s ≤ pend.length ∧ delim ∉ pend.take (sint.nat s)⌝ : IProp GF)
        $$ [s HI Hb Hbuf]
    · iexists W64 0, pend, perr
      iframe s HI
      isplitl
      · unfold bufio.readerRep
        iexists buf, r, w, lb, lrs, pre, post
        iframe Hb Hbuf Hpu Herr
        ipureintro; exact Hrw
      · ipureintro
        refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, ?_⟩
        rw [show sint.nat (W64 0) = 0 from rfl]; simp
    iclear Hpu Herr
    clear Hrw pend perr buf r w lb lrs pre post
    wp_for HL
    iunfold bufio.readerRep at Hrep
    icases Hrep with ⟨%buf, %r, %w, %lb, %lrs, %pre, %post, Hb, Hbuf, %Hrw, #Hpu', #Herr'⟩
    obtain ⟨Hr, Hw, Hpos, -, Hty⟩ := Hrw
    ihave %Hlen := ownSlice_len _ _ _ $$ Hbuf
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hbuf
    have hl : ((pre ++ pend ++ post).length : Int) = sint.Z buf.len := by
      rw [Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
    have h63 : sint.Z buf.len < 2 ^ 63 := by word
    have hl' := hl
    simp only [List.length_append] at hl'
    obtain ⟨Hs0, Hs1, Hs2⟩ := Hs
    have hrs : sint.Z (r + s) = pre.length + sint.Z s := by word
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (r + s) ∧ sint.Z (r + s) ≤ sint.Z w ∧
      sint.Z w ≤ sint.Z buf.cap from ⟨by omega, by omega, by omega⟩))]
    wp_auto
    ihave ⟨Hsl, Hback⟩ := bufio.ownSlice_sub_acc (r + s) w buf _ _ ⟨by omega, by omega, by omega⟩ $$ Hbuf
    have hsub : subslice (sint.nat (r + s)) (sint.nat w) (pre ++ pend ++ post) = pend.drop (sint.nat s) := by
      rw [show sint.nat (r + s) = pre.length + sint.nat s by word, show sint.nat w = (pre ++ pend).length by
        rw [List.length_append]; word, subslice, List.take_left, List.drop_append, List.drop_of_length_le (by omega),
        List.nil_append, Nat.add_sub_cancel_left]
    rw [hsub]
    wp_apply wp_IndexByte $$ [Hsl] as Hsl
    · iexact Hsl
    ihave Hbuf := Hback $$ Hsl
    have hsk : sint.nat s ≤ pend.length := by word
    have hfind := bufio.indexByte_rest pend (sint.nat s) delim hsk Hs2
    rcases hfind with
      ⟨i, l0, rest, hi, hpd, hl0, hln⟩ | ⟨hi, hnm⟩
    · -- found
      have hpl : pend.length = l0.length + 1 + rest.length := by rw [hpd]; simp only [List.length_append, List.length_singleton]
      have hsn : (sint.nat s : Int) = sint.Z s := Int.toNat_of_nonneg Hs0
      have hiz : sint.Z (W64 i) = i := bufio.sint_Z_W64_length (by omega)
      have he : sint.Z (r + (W64 i + s) + W64 1) = pre.length + l0.length + 1 := by word
      rw [hi]
      wp_if_destruct
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z (r + (W64 i + s) + W64 1) ∧
          sint.Z (r + (W64 i + s) + W64 1) ≤ sint.Z buf.cap from ⟨by omega, by omega, by omega⟩))]
        wp_auto
        ihave ⟨Hsl, Hback⟩ := bufio.ownSlice_sub_acc r (r + (W64 i + s) + W64 1) buf _ _
          ⟨by omega, by omega, by omega⟩ $$ Hbuf
        have hrn : sint.nat r = pre.length := by
          show (sint.Z r).toNat = _; rw [Hr]; exact Int.toNat_natCast _
        have hen : sint.nat (r + (W64 i + s) + W64 1) = (pre ++ (l0 ++ [delim])).length := by
          show (sint.Z _).toNat = _; rw [he]; simp only [List.length_append, List.length_singleton]; omega
        have hsub2 : subslice (sint.nat r) (sint.nat (r + (W64 i + s) + W64 1)) (pre ++ pend ++ post) = l0 ++ [delim] := by
          rw [hrn, hen, hpd,
            show pre ++ (l0 ++ [delim] ++ rest) ++ post = pre ++ (l0 ++ [delim]) ++ (rest ++ post) by
              simp only [List.append_assoc], subslice, List.take_left, List.drop_left]
        rw [hsub2]
        wp_for_post
        wp_join_done
        iexists l0 ++ [delim], _, interface.nil
        iframe line err b
        isplitl
        · unfold bufio.ownBufReaderLent
          iframe Hpkg Hrd
          iexists buf, _, w, lb, lrs, perr, pre, rest, post
          rw [show R ++ (l0 ++ [delim]) ++ rest = R ++ pend by rw [hpd, List.append_assoc],
            show pre ++ (l0 ++ [delim]) ++ rest ++ post = pre ++ pend ++ post by
              rw [hpd]; simp only [List.append_assoc]]
          iframe HI Hb Hsl Hback Hpu' Herr'
          ipureintro
          simp only [List.length_append, List.length_singleton] at Hpos ⊢
          exact ⟨by word, by omega, Hpos, Hty⟩
        · ileft; ipureintro; exact ⟨rfl, l0, rfl, hl0⟩
      · exfalso; have : sint.Z (W64 0) = 0 := rfl; omega
    rw [hi]
    wp_if_destruct
    · exfalso; have : sint.Z (W64 (-1)) = -1 := rfl; have : sint.Z (W64 0) = 0 := rfl; omega
    rcases perr with ep | _
    · -- a pending error: all that is buffered, and the error
      wp_auto
      rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z w ∧
          sint.Z w ≤ sint.Z buf.cap from ⟨by omega, by omega, by omega⟩))]
      wp_auto
      wp_apply bufio.Reader.readErr.wp_proof $$ Hb as Hb
      ihave ⟨Hsl, Hback⟩ := bufio.ownSlice_sub_acc r w buf _ _ ⟨by omega, by omega, by omega⟩ $$ Hbuf
      have hsub2 : subslice (sint.nat r) (sint.nat w) (pre ++ pend ++ post) = pend := by
        rw [show sint.nat r = pre.length by word, show sint.nat w = (pre ++ pend).length by
          rw [List.length_append]; word, subslice, List.take_left, List.drop_left]
      rw [hsub2]
      wp_for_post
      wp_join_done
      iexists pend, _, interface.ok ep
      iframe line err b
      isplitl
      · unfold bufio.ownBufReaderLent
        iframe Hpkg Hrd
        iexists buf, w, w, lb, lrs, interface.nil, pre, [], post
        rw [List.append_nil, List.append_nil]
        iframe HI Hb Hsl Hback Hpu'
        isplitl
        · ipureintro
          exact ⟨by omega, by simp; omega, Hpos, _root_.Perennial.io.ptrTyped_nil⟩
        · iapply bufio.errAt_nil'
      · iright
        iunfold _root_.Perennial.io.errAt at Herr'
        icases Herr' with (%h | #Ha)
        · cases h
        isplitr
        · ipureintro; exact ⟨by simp, Hty, hnm⟩
        imodintro; ileft; iexact Ha
    wp_auto
    wp_apply bufio.Reader.Buffered.wp_proof $$ Hb as Hb
    wp_if_destruct
    · -- the buffer is full
      have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by word)
      have hpost : post = [] := List.eq_nil_of_length_eq_zero (by word)
      subst hpre hpost
      wp_for_post
      wp_join_done
      iexists pend, buf, _
      iframe line err b
      rw [List.nil_append, List.append_nil]
      isplitl
      · unfold bufio.ownBufReaderLent
        iframe Hpkg Hrd
        iexists buf, w, w, lb, lrs, interface.nil, [], [], []
        simp only [List.append_nil, List.nil_append]
        iframe HI Hb Hbuf Hpu'
        isplitr
        · iintro H; iexact H
        isplitl
        · ipureintro
          simp only [List.nil_append, List.append_nil] at Hpos
          exact ⟨by simpa using Hw, by simpa using Hw, Hpos, _root_.Perennial.io.ptrTyped_nil⟩
        · iapply bufio.errAt_nil'
      · iright
        isplitr
        · ipureintro
          refine ⟨by simp, ?_, hnm⟩
          intro ii T h _
          cases h
          exact ⟨xf, rfl⟩
        imodintro; iright; iexact Hfull
    · -- read more
      wp_apply wp_fill br ri Pre S E R pend (pre ++ pend ++ post).length $$ [HI Hb Hbuf] as ⟨%more, %perr', -, HI, Hrep⟩
      · iframe Hrd HI
        isplitl
        · unfold bufio.readerRep
          iexists buf, r, w, lb, lrs, pre, post
          iframe Hb Hbuf Hpu' Herr'
          ipureintro
          exact ⟨Hr, Hw, Hpos, rfl, Hty⟩
        · ipureintro
          simp only [List.length_append]; word
      wp_for_post
      iframe
      iexists _, pend ++ more, perr'
      iframe s HI
      isplitl
      · unfold bufio.readerRep
        icases Hrep with ⟨%buf', %r', %w', %lb', %lrs', %pre', %post', Hb, Hbuf, %Hrw', #Hpu2, #Herr2⟩
        iexists buf', r', w', lb', lrs', pre', post'
        iframe Hb Hbuf Hpu2 Herr2
        ipureintro
        exact ⟨Hrw'.1, Hrw'.2.1, Hrw'.2.2.1, trivial, Hrw'.2.2.2.2⟩
      · ipureintro
        have hwr : sint.Z (w - r) = pend.length := by word
        have hwrn : sint.nat (w - r) = pend.length := by word
        rw [hwr, hwrn, List.take_left]
        exact ⟨by omega, by simp only [List.length_append]; omega, hnm⟩
  -- the last byte
  iunfold bufio.ownBufReaderLent at Hlent
  icases Hlent with ⟨-, -, %buf', %r', %w', %lb', %lrs', %perr', %pre', %pend', %post', HS, Hb, Hsl, Hback, %h, #Hpu', #Herr'⟩
  ihave %Hll := ownSlice_len _ _ _ $$ Hsl
  wp_if_destruct
  · obtain ⟨b0, hb0⟩ : ∃ b0, l[(sint.Z (ln.len - W64 1)).toNat]? = some b0 :=
      ⟨_, List.getElem?_eq_getElem (by have := Hll.1; have := Hll.2; word)⟩
    try rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z (ln.len - W64 1) ∧ sint.Z (ln.len - W64 1) < sint.Z ln.len from
      ⟨Hif, by word⟩))]
    wp_apply wp_load_slice_index ln (sint.Z (ln.len - W64 1)) l _ b0 Hif $$ [$Hsl] as Hsl
    · ipureintro; exact hb0
    iapply HΦ
    iexists l
    iframe Hres
    unfold bufio.ownBufReaderLent
    iframe Hpkg Hrd
    iexists buf', r', w', _, _, perr', pre', pend', post'
    iframe Hb
    iframe
    iframe Hpu' Herr'
    ipureintro; exact h
  · iapply HΦ
    iexists l
    iframe Hres
    unfold bufio.ownBufReaderLent
    iframe Hpkg Hrd
    iexists buf', r', w', _, _, perr', pre', pend', post'
    iframe Hb
    iframe
    iframe Hpu' Herr'
    ipureintro; exact h

end proof

end EtcdGrove
end Perennial
