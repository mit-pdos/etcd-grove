/-
`jsoncodec.Int(b, i, max)` (a signed integer field), `i` within `b`, `9 ≤ max < 2^63`, `c` the byte at
`j`, the first after the whitespace at `i`, the scan from `j` Done (a complete value there, of `n`
bytes): `intRes` (`0` and `Keep` for `null`; for a JSON number that is an optional `-` and decimal digits
in `[-max-1, max]`, its value and `Set`; else `0` and `TypeErr`, as real encoding/json reports a number
it cannot store, after decoding the rest), and the index after the value. Any bytes (#85 hashkv2,
2026-12-04, as `Uint.spec`). Proved in `Net/Proof/models_lab/jsoncodec/Int.lean`.
-/
module

public import Net.Spec.models_lab.jsoncodec.statusOf
public import Net.Spec.models_lab.jsoncodec.signed

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

/-- **What `Int` decodes** from the value `v` (its bytes) starting with `c`, with bound `mx`: the
integer and the status (`Set` 0, `Keep` 1, `TypeErr` 2). -/
def intRes (c : w8) (v : List w8) (mx : Nat) : Int × Nat :=
  if c = W8 110 then (0, 1) else (sgnVal v mx false, sgnStat v mx false)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev Int.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i mx : w64) (c : w8),
  9 ≤ uint.nat mx → uint.nat mx < 2 ^ 63 → uint.nat i ≤ bs.length →
  bs[JsonScan.skipEnd bs (uint.nat i)]? = some c →
  (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).1 = 0 →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.jsoncodec.Int')) (Val #b)) (Val #i)) (Val #mx))
  {{ RET (PairV
        (PairV #(W64 (intRes c ((bs.drop (JsonScan.skipEnd bs (uint.nat i))).take (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2) (uint.nat mx)).1)
          #(W64 ((intRes c ((bs.drop (JsonScan.skipEnd bs (uint.nat i))).take (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2) (uint.nat mx)).2 : Int)))
        #(W64 ((JsonScan.skipEnd bs (uint.nat i) + (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2 : Nat) : Int))); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
