/-
`jsoncodec.Bool(b, i)`, `i` within `b`, `c` the byte at `j`, the first after the whitespace at `i`,
the scan from `j` Done (a complete value there): `true`/`false` and `Set` for a boolean (`c` is `t`
or `f`), `false` and `Keep` for `null` (`c` is `n`), `false` and `TypeErr` otherwise; and the index
after the value. Any bytes (json-member, 2026-12-04; until then a boolean literal only, #24 J2 batch
2b; that form is `Bool.spec_plain`, `Net/Proof/models_lab/jsoncodec/DecPlain.lean`). Proved in
`Net/Proof/models_lab/jsoncodec/Bool.lean`.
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

/-- The JSON literal of a boolean. -/
def boolLit (x : Bool) : List w8 := if x then go!"true" else go!"false"

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev Bool.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (c : w8),
  uint.nat i ≤ bs.length → bs[JsonScan.skipEnd bs (uint.nat i)]? = some c →
  (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).1 = 0 →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.Bool')) (Val #b)) (Val #i))
  {{ RET (PairV (PairV #(decide (c = (W8 116)))
        #(if c = (W8 116) ∨ c = (W8 102) then W64 0 else if c = (W8 110) then W64 1 else W64 2))
        #(W64 ((JsonScan.skipEnd bs (uint.nat i) + (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2 : Nat) : Int))); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
