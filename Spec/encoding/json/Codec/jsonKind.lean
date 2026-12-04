/-
`jsonKind(c)` (the encoding/json model, `model.go`): the `UnmarshalTypeError`'s description of a JSON
value of first byte `c`. Total: it returns some string (no caller reads which).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Registry

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace encoding.json

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- See the file header. -/
abbrev jsonKind.spec : Prop :=
  ∀ (c : w8),
  {{ (True : IProp GF) }}
    (App (Val (@! encoding.json.jsonKind)) (Val #c))
  {{ (s : GoString), RET #s; True }}

end spec

end encoding.json
end Perennial
