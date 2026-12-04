/-
`jsoncodec.Valid(b)`, any `b`: whether `b` is one complete JSON value with only whitespace after it
(`validL`: `Scan` is Done, and only whitespace follows its end). Any bytes (json-member, 2026-12-04;
until then the `true` case only, ported from dsverify-lab's `wp_Valid_ok`; that form is
`Valid.spec_ok`, `Net/Proof/models_lab/jsoncodec/DecPlain.lean`). Proved in
`Net/Proof/models_lab/jsoncodec/Valid.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Scan.Lits
public import Net.Proof.models_lab.jsoncodec.Scan.Idx
public import Net.Proof.models_lab.jsoncodec.Scan.Def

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

/-- **`b` is one JSON value, whitespace after it** (what `Valid` decides): the scan is Done, and
only whitespace follows its end. -/
abbrev validL (bs : List w8) : Prop :=
  (JsonScan.scanF bs true).1 = W64 0 ∧ JsonScan.skipEnd bs (JsonScan.scanL bs true).2 = bs.length

/-- See the file header. -/
abbrev Valid.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.jsoncodec.Valid)) (Val #b))
  {{ RET #(decide (validL bs)); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
