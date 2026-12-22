/-
The driver's decimal helpers (`quepaxanet.go`): `digit(n)`, `n`'s last decimal digit, and
`digits(n)`, `n` in decimal (`opid.bstr (toString n)`), with the length of a decimal string. Used by
`Gen`'s values, `Conf.String` and `config`'s names.
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.Base
public import QuePaxa.Proof.raxos.Smr.OpId

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

open raxos

/-- A number below `10 ^ (k + 1)` has at most `k + 1` decimal digits. -/
theorem bstr_len_le : ∀ (k n : Nat), n < 10 ^ (k + 1) → (opid.bstr (toString n)).length ≤ k + 1
  | 0, n, h => by
    rw [opid.bstr_toString_rec, ite_eq_left (by simpa using h)]; simp
  | k + 1, n, h => by
    rw [opid.bstr_toString_rec]
    split
    · simp
    · have := bstr_len_le k (n / 10) (by rw [Nat.pow_succ] at h; omega)
      simp; omega

theorem bstr_len_w64 (n : w64) : (opid.bstr (toString (uint.nat n))).length ≤ 20 :=
  bstr_len_le 19 _ (by
    have : uint.nat n < 18446744073709551616 := by word
    show uint.nat n < 100000000000000000000; omega)

section strs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : raxos.examples.quepaxanet.Assumptions]

local notation "kpkg" => pkg_id.raxos.examples.quepaxanet

set_option goose.wp.extras true

/-- `digit(n)`: `n`'s last decimal digit. -/
theorem digit.wp_proof (n : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.digit)) (Val #n))
    {{ RET #([W8 (uint.Z (W64 48 + n % W64 10))] : GoString); True }} := by
  wp_start
  wp_auto
  wp_apply wp_slice_literal (V := w8) [W8 (uint.Z (W64 48 + n % W64 10))]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_apply wp_bytes_to_string $$ Hsl as Hsl
  wp_end

theorem digits.wp_proofLt (N : Nat) : ∀ n : w64, uint.nat n < N →
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.digits)) (Val #n))
    {{ RET #(opid.bstr (toString (uint.nat n))); True }} := by
  induction N with
  | zero => intro n h; omega
  | succ N ih =>
    intro n hn
    wp_start
    wp_auto
    wp_if_destruct
    · wp_apply digit.wp_proof
      rw [opid.bstr_toString_rec, ite_eq_left (by word)]
      have : (W8 (uint.Z (W64 48 + n % W64 10)) : w8) = BitVec.ofNat 8 (48 + uint.nat n) := by
        word
      rw [this]
      wp_end
    · wp_apply ih (n / W64 10) (by word)
      wp_apply digit.wp_proof
      rw [opid.bstr_toString_rec (uint.nat n), ite_eq_right (by word)]
      have h1 : uint.nat (n / W64 10) = uint.nat n / 10 := by word
      have h2 : (W8 (uint.Z (W64 48 + n % W64 10)) : w8) =
          BitVec.ofNat 8 (48 + uint.nat n % 10) := by
        word
      rw [h1, h2]
      wp_end

/-- `digits(n)`: `n` in decimal. -/
theorem wp_digits (n : w64) :
    {{ isPkgInit (PROP := IProp GF) kpkg }}
      (App (Val (@! raxos.examples.quepaxanet.digits)) (Val #n))
    {{ RET #(opid.bstr (toString (uint.nat n))); True }} :=
  digits.wp_proofLt (uint.nat n + 1) n (by omega)

end strs

end raxos.examples.quepaxanet
end Perennial
