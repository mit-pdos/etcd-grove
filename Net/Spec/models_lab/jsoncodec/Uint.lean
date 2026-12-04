/-
`jsoncodec.Uint(b, i, max)`, `i` within `b`, `max ≥ 9`, `c` the byte at `j`, the first after the
whitespace at `i`, the scan from `j` Done (a complete value there, of `n` bytes): `uintRes` (`0` and
`Keep` for `null`; the value and `Set` for decimal digits in range, `Digits`; `0` and `TypeErr`
otherwise), and the index after the value. Any bytes (json-member, 2026-12-04; until then the digits
of a number in range only, ported from dsverify-lab's `wp_Uint`; that form is `Uint.spec_plain`,
`Net/Proof/models_lab/jsoncodec/DecPlain.lean`). Proved in `Net/Proof/models_lab/jsoncodec/Uint.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Net.Proof.models_lab.jsoncodec.Scan.Idx
public import Net.Spec.models_lab.jsoncodec.Digits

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

/-- **What `Uint` decodes** from the value `v` (its bytes) starting with `c`, with bound `mx`: the
number and the status (`Set` 0, `Keep` 1, `TypeErr` 2). -/
def uintRes (c : w8) (v : List w8) (mx : Nat) : Nat × Nat :=
  if c = (W8 110) then (0, 1)
  else if JsonScan.isDig c = true then
    match digitsT v mx with
    | some x => (x, 0)
    | none => (0, 2)
  else (0, 2)

/-- See the file header. -/
abbrev Uint.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i mx : w64) (c : w8),
  9 ≤ uint.nat mx → uint.nat i ≤ bs.length → bs[JsonScan.skipEnd bs (uint.nat i)]? = some c →
  (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).1 = 0 →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.jsoncodec.Uint)) (Val #b)) (Val #i)) (Val #mx))
  {{ RET (PairV
        (PairV #(W64 ((uintRes c ((bs.drop (JsonScan.skipEnd bs (uint.nat i))).take (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2) (uint.nat mx)).1 : Int))
          #(W64 ((uintRes c ((bs.drop (JsonScan.skipEnd bs (uint.nat i))).take (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2) (uint.nat mx)).2 : Int)))
        #(W64 ((JsonScan.skipEnd bs (uint.nat i) + (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2 : Nat) : Int))); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
