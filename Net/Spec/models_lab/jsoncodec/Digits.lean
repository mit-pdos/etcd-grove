/-
`jsoncodec.Digits(b, i, j, max)`, `j` within `b`, `max ≥ 9` or `b[i:j]` digits of value at most `max`: `digitsT` of `b[i:j]` (its value and
`true` when it is at least one decimal digit, only digits, of value at most `max`; `0` and `false`
otherwise). Any bytes (json-member, 2026-12-04; until then digits in range only, ported from
dsverify-lab's `wp_Digits`). Proved in `Net/Proof/models_lab/jsoncodec/Digits.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Net.Proof.models_lab.jsoncodec.Scan.Idx

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- **What `Digits` parses from `s`** with bound `mx`: `s`'s value when `s` is nonempty, all
decimal digits, of value at most `mx`; else `none`. -/
def digitsT (s : List w8) (mx : Nat) : Option Nat :=
  if s ≠ [] ∧ (∀ c ∈ s, JsonScan.isDig c = true) ∧ JsonScan.valD s ≤ mx then
    some (JsonScan.valD s) else none

/-- See the file header. -/
abbrev Digits.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i j mx : w64),
  (9 ≤ uint.nat mx ∨
    (digitsT ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) (uint.nat mx)).isSome) →
  uint.nat j ≤ bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (App (Val (@! models_lab.jsoncodec.Digits)) (Val #b)) (Val #i))
      (Val #j)) (Val #mx))
  {{ RET (match digitsT ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) (uint.nat mx) with
      | some x => PairV #(W64 (x : Int)) #true
      | none => PairV #(W64 0) #false); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
