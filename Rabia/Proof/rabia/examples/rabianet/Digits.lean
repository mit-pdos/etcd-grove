/- Lean-first (no Rocq counterpart).

`digit(n)` and `digits(n)` (`rabianet.go`): a one-byte string, and a non-empty string of at most 20
bytes (vr's `KitProofDefs.lean`'s, without the digits' characters, which rabia needs not). Lemmas
over the code shared by `CodecProof` (`Gen`'s put values `"v<c>-<j>"`) and `ConfProof` (`Conf`'s
`String`), so neither proof imports the other.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

set_option goose.wp.extras true

theorem digit.wp_proof (n : w64) :
    {{ (True : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.digit)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s.length = 1⌝ }} := by
  wp_start as -
  wp_auto
  wp_apply wp_slice_literal (V := w8) (t := go.byte) _
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, _⟩
  wp_apply wp_bytes_to_string $$ Hsl as Hsl
  iapply HΦ
  ipureintro; rfl

theorem digits.wp_proofAux (k : Nat) : ∀ n : w64, uint.nat n < 10 ^ (k + 1) →
    {{ (True : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.digits)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s ≠ [] ∧ s.length ≤ k + 1⌝ }} := by
  induction k with
  | zero =>
    intro n hn
    wp_start as -
    wp_auto
    wp_if_destruct
    · wp_apply digit.wp_proof as %s %Hs
      iapply HΦ
      ipureintro
      refine ⟨?_, by omega⟩
      intro h; rw [h] at Hs; simp at Hs
    · exfalso; simp at hn; word
  | succ k ih =>
    intro n hn
    wp_start as -
    wp_auto
    wp_if_destruct
    · wp_apply digit.wp_proof as %s %Hs
      iapply HΦ
      ipureintro
      refine ⟨?_, by omega⟩
      intro h; rw [h] at Hs; simp at Hs
    · wp_apply ih (n / W64 10) (by rw [Nat.pow_succ] at hn; word) as %s1 %Hs1
      wp_apply digit.wp_proof as %s2 %Hs2
      iapply HΦ
      ipureintro
      refine ⟨by simp [Hs1.1], by simp; omega⟩

/-- `digits(n)`: a non-empty string of at most 20 bytes. -/
theorem wp_digits (n : w64) :
    {{ (True : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.digits)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s ≠ [] ∧ s.length ≤ 20⌝ }} := by
  iintro %Φ - HΦ
  iapply digits.wp_proofAux 19 n (by word) $$ []
  · itrivial
  iintro !> %s %Hs
  iapply HΦ
  ipureintro
  exact Hs

end proof

end Perennial.rabia.examples.rabianet
