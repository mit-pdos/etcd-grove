/-
`pbcodec.EncodeBool(v)`: a `bool`'s varint value, 1 or 0 (`protowire.EncodeBool`), what the generated
`PbModelSize`/`PbModelAppend` of a message with a `bool` field size and write. Lean-first (#37 stage S3d).
-/
module

public import Net.Proof.models_lab.pbcodec.WireDefs

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbcodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

/-- See the file header. -/
abbrev EncodeBool.spec : Prop :=
  ∀ (v : Bool),
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.EncodeBool)) (Val #v))
  {{ RET #(if v then W64 1 else W64 0); True }}

end spec

end models_lab.pbcodec
end Perennial
