/- Lean-first (no Rocq counterpart).

# `int(x)` and `uint64(x)` of a `float64`

Perennial's conversion rule `convert_float64_to_integer` (since Perennial `b6a3ea1fa`) gives the
truncation of `x` when the target type represents it, and an arbitrary value otherwise; `wp_auto`
leaves the rule's `if` in the goal. Perennial proves the spec of that expression at `int64` only
(`wp_float64_to_int64`); `wp_float64_to_int` and `wp_float64_to_uint64` are it at `int` and `uint64`,
re-proved the same way. Proposed for Perennial, beside `wp_float64_to_int64`
(`notes/perennial-changes.md`, "`int(x)`/`uint64(x)` of a float: only `int64` has a spec").
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory
public import Perennial.Golang.Theory.FloatRound

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section wp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
variable {s : Stuckness} {E : CoPset}

/-- **`int(x)` of a `float64`**, the expression `wp_auto` leaves after the conversion's step (as
`wp_float64_to_int64`): some `int`, which is the truncation `n` of `x` whenever `n` fits. -/
theorem wp_float64_to_int (v : w64) :
    {{ (True : IProp GF) }}
      (if (float64Trunc v).any
          (fun n => (go.integerBounds go.int).1 ≤ n ∧ n ≤ (go.integerBounds go.int).2) then
        App (Val (GoInstruction (Convert go.untypedInt go.int))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 go.int))) ArbitraryInt : Expr) @ s; E
    {{ (x : w64), RET #x;
      ⌜∀ n, float64Trunc v = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → x = W64 n⌝ }} := by
  iintro %Φ _ HΦ
  by_cases hc : ∃ n, float64Trunc v = some n ∧ -2 ^ 63 ≤ n ∧ n < 2 ^ 63
  · obtain ⟨n, hn, hlo, hhi⟩ := hc
    rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_int]; exact hlo)
      (by rw [go.integerBounds_int]; simp only; omega)]
    wp_auto
    iapply HΦ
    ipureintro
    intro n' hn' _ _
    rw [hn] at hn'
    cases hn'
    rfl
  · have hfalse : (float64Trunc v).any
        (fun n => (go.integerBounds go.int).1 ≤ n ∧ n ≤ (go.integerBounds go.int).2) = false := by
      rw [go.integerBounds_int]
      cases h : float64Trunc v with
      | none => rfl
      | some n =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro ⟨h1, h2⟩
        exact hc ⟨n, h, h1, by omega⟩
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    wp_apply wp_ArbitraryInt as %x _
    iapply HΦ
    ipureintro
    intro n hn hlo hhi
    exact absurd ⟨n, hn, hlo, hhi⟩ hc

/-- **`uint64(x)` of a `float64`**, the expression `wp_auto` leaves after the conversion's step (as
`wp_float64_to_int64`): some `uint64`, which is the truncation `n` of `x` whenever `n` fits. -/
theorem wp_float64_to_uint64 (v : w64) :
    {{ (True : IProp GF) }}
      (if (float64Trunc v).any
          (fun n => (go.integerBounds go.uint64).1 ≤ n ∧ n ≤ (go.integerBounds go.uint64).2) then
        App (Val (GoInstruction (Convert go.untypedInt go.uint64))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 go.uint64))) ArbitraryInt : Expr) @ s; E
    {{ (x : w64), RET #x;
      ⌜∀ n, float64Trunc v = some n → 0 ≤ n → n < 2 ^ 64 → x = W64 n⌝ }} := by
  iintro %Φ _ HΦ
  by_cases hc : ∃ n, float64Trunc v = some n ∧ 0 ≤ n ∧ n < 2 ^ 64
  · obtain ⟨n, hn, hlo, hhi⟩ := hc
    rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_uint64]; exact hlo)
      (by rw [go.integerBounds_uint64]; simp only; omega)]
    wp_auto
    iapply HΦ
    ipureintro
    intro n' hn' _ _
    rw [hn] at hn'
    cases hn'
    rfl
  · have hfalse : (float64Trunc v).any
        (fun n => (go.integerBounds go.uint64).1 ≤ n ∧ n ≤ (go.integerBounds go.uint64).2) =
          false := by
      rw [go.integerBounds_uint64]
      cases h : float64Trunc v with
      | none => rfl
      | some n =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro ⟨h1, h2⟩
        exact hc ⟨n, h, h1, by omega⟩
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    wp_apply wp_ArbitraryInt as %x _
    iapply HΦ
    ipureintro
    intro n hn hlo hhi
    exact absurd ⟨n, hn, hlo, hhi⟩ hc

end wp

end Perennial
