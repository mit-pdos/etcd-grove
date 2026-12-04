/-
`unmarshalElems(data, v)` (the encoding/json model's element dispatch, `model.go`,
`notes/json-model.md`) where it takes no route (`elemsNone`: no `*E` with the generated methods to
decode through): it returns `false` and a nil error, having done nothing, and `Unmarshal` and
`Decoder.Decode` go on to the registered codec.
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
abbrev unmarshalElems.spec : Prop :=
  ∀ (data : GoSlice) (ptr : GoInterface), elemsNone (GF := GF) ptr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
    (App (App (Val (@! encoding.json.unmarshalElems)) (Val #data)) (Val #ptr))
  {{ RET (PairV #false #(interface.nil : GoInterface)); True }}

end spec

end encoding.json
end Perennial
