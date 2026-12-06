/-
`nesting(b)` (the encoding/json model's copy of `jsoncodec.Nesting`, `model.go`; #85 M1): `nestRun 0 0
false bs` (`Net/Proof/models_lab/jsoncodec/Compact.lean`), the deepest nesting of arrays and objects
outside strings, for any bytes that do not end in a backslash (as `jsoncodec.Nesting.spec`).
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Compact
public import GeneratedProof.encoding.json

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace encoding.json

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- See the file header. -/
abbrev nesting.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (hl : bs.getLast? ≠ some 92#8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! encoding.json.nesting)) (Val #b))
  {{ RET #(models_lab.jsoncodec.nestRun (W64 0) (W64 0) false bs); b ↦*{dq} bs }}

end spec

end encoding.json
end Perennial
