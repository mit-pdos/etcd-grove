/-
`jsoncodec.Member(b, i)`, `i` within `b`, an opening quote at `j`, the first byte after the
whitespace at `i`, whose string closes within `b` (`unqEnd`, the index of its closing quote, is in
`b`): the key's decoded contents (`Str`: `unqFrom`) and the index after the first byte after the
whitespace that follows the key (the colon, in valid JSON). Any bytes (json-member, 2026-12-04;
until then `"key":` with a plain key and no whitespace, ported from dsverify-lab's `wp_Member`; that
form is `Member.spec_plain`, `Net/Proof/models_lab/jsoncodec/DecPlain.lean`). Proved in
`Net/Proof/models_lab/jsoncodec/Member.lean`.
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
abbrev Member.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64),
  uint.nat i ≤ bs.length → bs[JsonScan.skipEnd bs (uint.nat i)]? = some (W8 34) →
  unqEnd bs (JsonScan.skipEnd bs (uint.nat i) + 1) < bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.Member)) (Val #b)) (Val #i))
  {{ RET (PairV #(unqFrom bs (JsonScan.skipEnd bs (uint.nat i) + 1))
      #(W64 ((JsonScan.skipEnd bs (unqEnd bs (JsonScan.skipEnd bs (uint.nat i) + 1) + 1) + 1 : Nat) : Int)));
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
