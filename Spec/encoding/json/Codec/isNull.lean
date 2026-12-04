/-
`isNull(data)` (the encoding/json model's element dispatch, `model.go`, `notes/json-model.md`): of
bytes with a byte that is not whitespace (so `data[skipSpace(data)]` is in bounds), whether that
byte is `n` (`isNullB`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Elems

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
abbrev isNull.spec : Prop :=
  ∀ (data : GoSlice) (dq : DFrac) (bs : List w8), leadSpace bs < bs.length →
  {{ (data ↦*{dq} bs : IProp GF) }}
    (App (Val (@! encoding.json.isNull)) (Val #data))
  {{ RET #(isNullB bs); data ↦*{dq} bs }}

end spec

end encoding.json
end Perennial
