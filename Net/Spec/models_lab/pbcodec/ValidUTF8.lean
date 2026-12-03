/-
`pbcodec.ValidUTF8(b)`: whether `b`'s bytes are valid UTF-8 (`utf8Valid`, Go's `unicode/utf8.Valid`). `b` is
only read. Lean-first (#37 S5).
-/
module

public import Net.Proof.models_lab.pbcodec.Utf8Defs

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
abbrev ValidUTF8.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ValidUTF8)) (Val #b))
  {{ RET #(utf8Valid bs); b ↦*{dq} bs }}

end spec

end models_lab.pbcodec
end Perennial
