/-
`jsoncodec.statusOf(b, i, j, max, plus)`, `j` within `b`, `9 ≤ max < 2^63`: `sgnStat` of `b[i:j]`
(`Set` 0 if it is a signed integer in `[-max-1, max]`, `signedParts`' syntax then `Digits`; else
`TypeErr` 2). Any bytes (#85 hashkv2, 2026-12-04). Proved in
`Net/Proof/models_lab/jsoncodec/statusOf.lean`.
-/
module

public import Net.Spec.models_lab.jsoncodec.signedParts
public import Net.Spec.models_lab.jsoncodec.Digits

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

/-- **`statusOf` of the bytes `v`** with bound `mx`: `0` (`Set`) or `2` (`TypeErr`). -/
def sgnStat (v : List w8) (mx : Nat) (plus : Bool) : Nat :=
  if (sgnPartsV v plus).2.2 = true then
    match digitsT (v.drop (sgnPartsV v plus).2.1) (if (sgnPartsV v plus).1 then mx + 1 else mx) with
    | some _ => 0
    | none => 2
  else 2

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev statusOf.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i j mx : w64) (plus : Bool),
  9 ≤ uint.nat mx → uint.nat mx < 2 ^ 63 → uint.nat j ≤ bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (App (App (Val (@! models_lab.jsoncodec.statusOf)) (Val #b)) (Val #i))
      (Val #j)) (Val #mx)) (Val #plus))
  {{ RET #(W64 (sgnStat ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) (uint.nat mx) plus : Int));
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
