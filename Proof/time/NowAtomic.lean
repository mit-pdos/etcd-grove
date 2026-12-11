/-
The proof of `time.Now.atomicSpec` (`Spec/time/NowAtomic.lean`; etcd-grove#90, S5,
`notes/lease-timing-s5.md` §12): S2's proof of `time.Now` (Perennial, `Proof/time/Now.lean`), the
caller's update passed to `runtimeNow()`. Until the S2 swap (2026-12-06) the interim axiom
`time.Now.interim_atomic_wp_proof`. Lean-first.
-/
module

public import Spec.time.NowAtomic
public import Spec.time.runtimeNowAtomic

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Clock

/-- `Now`'s `wall` with a monotonic reading (the flag, the seconds since 1885 `x` in 33 bits, the nanoseconds
`n` in 30) has `x` as its seconds field (`Time.wallSec`). -/
theorem now_wall_bits (x : w64) (n : w32) (h0 : 0 ≤ sint.Z n) (h1 : sint.Z n < 2 ^ 30)
    (hx : x >>> W64 33 = W64 0) :
    (W64 9223372036854775808 ||| x <<< W64 30 ||| W64 (sint.Z n)) <<< W64 1 >>> W64 31 = x := by
  have e1 : (W64 1 : w64).toNat = 1 := by decide
  have e30 : (W64 30 : w64).toNat = 30 := by decide
  have e31 : (W64 31 : w64).toNat = 31 := by decide
  have e33 : (W64 33 : w64).toNat = 33 := by decide
  have hxb : ∀ i, 33 ≤ i → x.getLsbD i = false := by
    intro i hi
    have h := congrArg (fun y : w64 => y.getLsbD (i - 33)) hx
    have hz : (W64 0 : w64) = 0#64 := rfl
    simp only [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, e33, hz,
      BitVec.getLsbD_zero] at h
    rwa [Nat.add_sub_cancel' hi] at h
  have hy : ∀ i, 30 ≤ i → (W64 (sint.Z n) : w64).getLsbD i = false := by
    intro i hi
    have hp : (2 : Nat) ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    simp only [BitVec.getLsbD, W64, BitVec.toNat_ofInt]
    apply Nat.testBit_lt_two_pow
    omega
  have hf : ∀ i, i < 63 → (W64 9223372036854775808 : w64).getLsbD i = false := by
    intro i hi
    have h : (W64 9223372036854775808 : w64) = BitVec.twoPow 64 63 := by decide
    rw [h, BitVec.getLsbD_twoPow]
    simp; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, e1, e30, e31]
  by_cases h33 : i < 33
  · have ha : 31 + i - 1 = 30 + i := by omega
    rw [ha, hf _ (by omega), hy _ (by omega)]
    have hb : 30 + i - 30 = i := by omega
    have c1 : decide (31 + i < 64) = true := by simp; omega
    have c2 : decide (30 + i < 64) = true := by simp; omega
    have c3 : decide (30 + i < 30) = false := by simp
    rw [c1, c2, c3]
    simp
  · rw [hxb i (by omega)]
    have : ¬ (31 + i < 64) := by omega
    simp [this]

/-- `Now`'s seconds since 1885 `sec + (unixToInternal − wallToInternal)`, below `2^33` (`Now`'s test), as an
integer: `sec + 2682288000`. -/
theorem now_wall_sec (sec : w64) (hx : (sec + (W64 62135596800 - W64 59453308800)) >>> W64 33 = W64 0) :
    uint.Z (sec + (W64 62135596800 - W64 59453308800)) = sint.Z sec + 2682288000 := by
  have hc : (W64 62135596800 - W64 59453308800 : w64) = W64 2682288000 := by decide
  rw [hc] at hx ⊢
  have e2 : (W64 2682288000 : w64).toNat = 2682288000 := by decide
  have e33 : (W64 33 : w64).toNat = 33 := by decide
  have hlt : (sec + W64 2682288000).toNat < 2 ^ 33 := by
    have h := congrArg BitVec.toNat hx
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, e33, Nat.shiftRight_eq_div_pow] at h
    have h0 : (W64 0 : w64).toNat = 0 := by decide
    rw [h0] at h
    exact Nat.lt_of_div_eq_zero (by decide) h
  simp only [uint.Z, sint.Z]
  rw [BitVec.toNat_add, e2] at hlt ⊢
  rw [BitVec.toInt_eq_toNat_cond]
  have hl := sec.isLt
  split <;> omega

/-- (#90 r51) `Now`'s small `wall` (no monotonic reading: the nanoseconds alone) keeps them. -/
theorem now_nsec_small_mask (n : w32) (h0 : 0 ≤ sint.Z n) (h1 : sint.Z n < 2 ^ 30) :
    (W64 (sint.Z n) : w64) &&& W64 1073741823 = W64 (sint.Z n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, _root_.Perennial.time.getLsbD_nsecMask]
  by_cases h30 : i < 30
  · simp [h30]
  · have hy : (W64 (sint.Z n) : w64).getLsbD i = false := by
      have hp : (2 : Nat) ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [BitVec.getLsbD, W64, BitVec.toNat_ofInt]
      apply Nat.testBit_lt_two_pow
      omega
    simp [h30, hy]

/-- (#90 r51) `Now`'s monotonic `wall` (the flag, the seconds field, the nanoseconds) keeps the nanoseconds. -/
theorem now_nsec_mono_mask (x : w64) (n : w32) (h0 : 0 ≤ sint.Z n) (h1 : sint.Z n < 2 ^ 30) :
    (W64 9223372036854775808 ||| x <<< W64 30 ||| W64 (sint.Z n)) &&& W64 1073741823 = W64 (sint.Z n) := by
  have e30 : (W64 30 : w64).toNat = 30 := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
    _root_.Perennial.time.getLsbD_nsecMask, _root_.Perennial.time.getLsbD_hasMonotonic, e30]
  by_cases h30 : i < 30
  · simp [h30, show i ≠ 63 by omega]
  · have hy : (W64 (sint.Z n) : w64).getLsbD i = false := by
      have hp : (2 : Nat) ^ 30 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [BitVec.getLsbD, W64, BitVec.toNat_ofInt]
      apply Nat.testBit_lt_two_pow
      omega
    simp [h30, hy]

/-- (#90 r51) The nanoseconds `nsec` of a `wall` whose low bits are `nsec` (below a second). -/
theorem now_nsecOf_of_mask [GooseExts] (w : w64) (n : w32) (h0 : 0 ≤ sint.Z n) (h1 : sint.Z n < 1000000000)
    (hw : w &&& W64 1073741823 = W64 (sint.Z n)) (e : w64) (l : Loc) :
    sint.Z (_root_.Perennial.time.Time.nsecOf { wall' := w, ext' := e, loc' := l }) < 1000000000 := by
  unfold _root_.Perennial.time.Time.nsecOf
  simp only
  rw [hw]
  have hu : uint.Z (W64 (sint.Z n) : w64) = sint.Z n := by word
  rw [hu]
  have hn : (W32 (sint.Z n) : w32) = n := by word
  rw [hn]
  exact h1

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.Now.atomic_wp_proof
    (wp_runtimeNow : time.runtimeNow.atomicSpec (GF := GF) (hG := hG)) :
    time.Now.atomicSpec (GF := GF) (hG := hG) := by
  intro r Q
  wp_start as ⟨#Hlb, HAU⟩
  ihave #Hi := _root_.Perennial.time.isInit_access $$ Hpkg
  icases Hi with ⟨⟨%sn, #Hsn⟩, ⟨%loc, #Hloc⟩, -⟩
  wp_auto
  wp_apply (wp_runtimeNow r Q) $$ [$Hlb $HAU] as %sec %nsec %mono ⟨%Hn, %Hle, %HS3, #Hlb', ⟨%τ', HQ⟩⟩
  have hnm : ∀ e l, _root_.Perennial.time.Time.hasMono
      { wall' := W64 (sint.Z nsec), ext' := e, loc' := l } = false := fun e l =>
    _root_.Perennial.time.Time.hasMono_small_wall _ Hn.1 (by omega) e l
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals wp_end
  · iexists (W64 0), sn, τ'
    iframe Hlb' Hsn HQ
    isplitr
    · ipureintro; exact Hle
    isplitr
    · ipureintro; intro h; rw [hnm] at h; cases h
    iexists sec
    ipureintro
    refine ⟨fun h => absurd rfl h, fun h => ?_, HS3,
      now_nsecOf_of_mask _ nsec Hn.1 Hn.2 (now_nsec_small_mask nsec Hn.1 (by omega)) _ _⟩
    rw [hnm] at h; cases h
  · iexists mono, sn, τ'
    iframe Hlb' Hsn HQ
    isplitr
    · ipureintro; exact Hle
    isplitr
    · ipureintro; exact fun _ => rfl
    iexists sec
    ipureintro
    have hx : (sec + (W64 62135596800 - W64 59453308800)) >>> W64 33 = W64 0 := Hif
    refine ⟨fun _ _ => _root_.Perennial.time.Time.hasMono_or_flag _ _ _ _, fun _ => ?_, HS3,
      now_nsecOf_of_mask _ nsec Hn.1 Hn.2 (now_nsec_mono_mask _ nsec Hn.1 (by omega)) _ _⟩
    unfold _root_.Perennial.time.Time.wallSec
    simp only
    rw [now_wall_bits _ nsec Hn.1 (by omega) hx]
    exact now_wall_sec sec hx
  · iexists mono, sn, τ'
    iframe Hlb' Hsn HQ
    isplitr
    · ipureintro; exact Hle
    isplitr
    · ipureintro; intro h; rw [hnm] at h; cases h
    iexists sec
    ipureintro
    refine ⟨fun _ hw => absurd (_root_.Perennial.time.wallMonoWindow_shift hw) Hif, fun h => ?_, HS3,
      now_nsecOf_of_mask _ nsec Hn.1 Hn.2 (now_nsec_small_mask nsec Hn.1 (by omega)) _ _⟩
    rw [hnm] at h; cases h

end proof

end EtcdGrove
end Perennial
