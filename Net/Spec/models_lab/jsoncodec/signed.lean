/-
`jsoncodec.signed(b, i, j, max, plus)`, `j` within `b`, `9 ≤ max < 2^63`: `sgnVal` of `b[i:j]` (its
value when `statusOf` says `Set`, else `0`), as a word (`-m` for a negative of magnitude `m`, also
`m = max + 1`). Any bytes (#85 hashkv2, 2026-12-04). Proved in
`Net/Proof/models_lab/jsoncodec/signed.lean`.
-/
module

public import Net.Spec.models_lab.jsoncodec.signedParts
public import Net.Spec.models_lab.jsoncodec.Digits

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

/-- **`signed` of the bytes `v`** with bound `mx`: the integer, or `0`. -/
def sgnVal (v : List w8) (mx : Nat) (plus : Bool) : Int :=
  if (sgnPartsV v plus).2.2 = true then
    match digitsT (v.drop (sgnPartsV v plus).2.1) (if (sgnPartsV v plus).1 then mx + 1 else mx) with
    | some m => if (sgnPartsV v plus).1 then -(m : Int) else (m : Int)
    | none => 0
  else 0

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev signed.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i j mx : w64) (plus : Bool),
  9 ≤ uint.nat mx → uint.nat mx < 2 ^ 63 → uint.nat j ≤ bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (App (App (Val (@! models_lab.jsoncodec.signed)) (Val #b)) (Val #i))
      (Val #j)) (Val #mx)) (Val #plus))
  {{ RET #(W64 (sgnVal ((bs.drop (uint.nat i)).take (uint.nat j - uint.nat i)) (uint.nat mx) plus));
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
