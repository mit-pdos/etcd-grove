/-
`pbcodec.ValidString(s)`: whether `s` is valid UTF-8 (`utf8Valid`, Go's `unicode/utf8.ValidString`).
Lean-first (#37 S5).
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
abbrev ValidString.spec : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.pbcodec.ValidString)) (Val #s))
  {{ RET #(utf8Valid s); True }}

end spec

end models_lab.pbcodec
end Perennial
