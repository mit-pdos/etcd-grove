/-
The pure lemmas of the model's validity checks `valid` and `validBy` (moved out of
`Codec/valid.lean`, 2026-12-04, so that both proofs import them: a proof imports no proof).
-/
module

public import Proof.encoding.json.Registry

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `leadSpace l` is `l`'s length exactly when every byte of `l` is whitespace. -/
theorem leadSpace_eq_length (l : List w8) :
    leadSpace l = l.length ↔ ∀ c ∈ l, isSpaceB c = true := by
  unfold leadSpace
  induction l with
  | nil => simp
  | cons c t ih =>
    by_cases hc : isSpaceB c = true
    · simp [hc, ih]
    · simp [hc]

/-- The value's end `n` (at most the input's length, a slice's length) as a signed index. -/
theorem valid_arith (n len : w64) (k : Nat) (hn : uint.nat n ≤ k) (hlen : k = sint.nat len)
    (hlen0 : 0 ≤ sint.Z len) :
    0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z len ∧ sint.nat n = uint.nat n := by
  subst hlen
  have h1 : (uint.nat n : Int) ≤ sint.Z len :=
    Int.le_trans (Int.ofNat_le.mpr hn) (Int.le_of_eq (Int.toNat_of_nonneg hlen0))
  have hz : sint.Z n = uint.Z n := by word
  refine ⟨by rw [hz]; word, by rw [hz]; word, ?_⟩
  show (BitVec.toInt n).toNat = BitVec.toNat n
  rw [show BitVec.toInt n = (BitVec.toNat n : Int) from hz]
  simp

/-- `leadSpace` is at most the list's length. -/
theorem leadSpace_le (l : List w8) : leadSpace l ≤ l.length := by
  unfold leadSpace; exact (List.takeWhile_prefix _).length_le

/-- The comparison `valid` returns is `jsonValid`, once the scanner found a complete value. -/
theorem valid_eq (F : List w8 → Bool → w64 × w64) (bs : List w8) (len : w64)
    (hF : (F bs true).1 = W64 0) (hn : uint.nat (F bs true).2 ≤ bs.length)
    (hlen : bs.length = sint.nat len) (hlen0 : 0 ≤ sint.Z len) :
    decide (W64 (leadSpace (bs.drop (sint.nat (F bs true).2))) = len - (F bs true).2) =
      decide (models_lab.jsoncodec.jsonValid F bs) := by
  obtain ⟨-, -, hnn⟩ := valid_arith (F bs true).2 len bs.length hn hlen hlen0
  rw [hnn]
  generalize hm : (F bs true).2 = m at hn ⊢
  have hjv : models_lab.jsoncodec.jsonValid F bs ↔
      ∀ c ∈ bs.drop (uint.nat m), isSpaceB c = true := by
    unfold models_lab.jsoncodec.jsonValid
    rw [hm]
    constructor
    · rintro ⟨-, -, h3⟩; intro c hc; rw [isSpaceB_spaceB]; exact h3 c hc
    · intro h3; exact ⟨hF, hn, fun c hc => by rw [← isSpaceB_spaceB]; exact h3 c hc⟩
  have hle := leadSpace_le (bs.drop (uint.nat m))
  have hlt : bs.length < 2 ^ 63 := by
    have h3 : ((bs.length : Nat) : Int) = BitVec.toInt len := by
      rw [hlen]; exact Int.toNat_of_nonneg hlen0
    have : BitVec.toInt len < 2 ^ 63 := by word
    omega
  have hw : W64 (leadSpace (bs.drop (uint.nat m)) : Int) = len - m ↔
      leadSpace (bs.drop (uint.nat m)) = (bs.drop (uint.nat m)).length := by
    rw [List.length_drop]
    have hl : (bs.length : Int) = sint.Z len := by
      rw [hlen]; exact Int.toNat_of_nonneg hlen0
    constructor
    · intro h
      have := congrArg uint.Z h
      simp only [List.length_drop] at hle
      word
    · intro h
      rw [h]
      word
  rw [← leadSpace_eq_length] at hjv
  simp only [hw, hjv]

end lemmas

end encoding.json
end Perennial
