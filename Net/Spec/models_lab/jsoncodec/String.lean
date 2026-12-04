/-
`jsoncodec.String(b, i)`, `i` within `b`, `c` the byte at `j`, the first after the whitespace at `i`:
a string (`c` a quote) gives its decoded contents (`Str`: `unqFrom`), `Set`, and the index after it;
any other value (complete at `j`: the scan from `j` is Done) gives `""`, `Keep` for `null` (`c` is
`n`) or `TypeErr`, and the index after it. Any bytes (json-member, 2026-12-04; until then a plain
string only, ported from dsverify-lab's `wp_String`; the plain form is `String.spec_plain`,
`Net/Proof/models_lab/jsoncodec/DecPlain.lean`). Proved in `Net/Proof/models_lab/jsoncodec/String.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Net.Proof.models_lab.jsoncodec.Scan.Idx
public import Net.Proof.models_lab.jsoncodec.Unquote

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

/-- See the file header. -/
abbrev String.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (c : w8),
  uint.nat i ≤ bs.length → bs[JsonScan.skipEnd bs (uint.nat i)]? = some c →
  (c ≠ (W8 34) → (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).1 = 0) →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.String)) (Val #b)) (Val #i))
  {{ RET (if c = (W8 34) then
        PairV (PairV #(unqFrom bs (JsonScan.skipEnd bs (uint.nat i) + 1)) #(W64 0))
          #(W64 ((unqEnd bs (JsonScan.skipEnd bs (uint.nat i) + 1) + 1 : Nat) : Int))
      else
        PairV (PairV #(go!"") #(if c = (W8 110) then W64 1 else W64 2))
          #(W64 ((JsonScan.skipEnd bs (uint.nat i) +
            (JsonScan.scanL (bs.drop (JsonScan.skipEnd bs (uint.nat i))) true).2 : Nat) : Int)));
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
