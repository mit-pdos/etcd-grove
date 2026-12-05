/-
`elemCodec(t)` (the encoding/json model's, `model.go`: the element dispatch, `notes/json-model.md`)
at the type `E` of `t`: a new `*E` (`reflect.New(t).Interface()`), returned as a `modelElem` when
`*E` has the generated methods `JSONModelUnmarshal` and `JSONModelScan`, else `nil` and `false`.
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

/-- See the file header: `p` is the new `*E` (allocated either way, a zero `E`). -/
abbrev elemCodec.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {E : go.GoType}
    [IntoValTyped (GF := GF) V E],
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
    (App (Val (@! encoding.json.elemCodec))
      (Val #(interface.mkOk reflect.rtype.ty #(reflect.rtype.mk (go.tok E)))))
  {{ (p : Loc), RET (PairV
      #(if go.typeSetContains (go.PointerType E) encoding.json.modelElem.ty then
          interface.mkOk (go.PointerType E) #p else (interface.nil : GoInterface))
      #(go.typeSetContains (go.PointerType E) encoding.json.modelElem.ty));
    p ↦ zero_val V }}

end spec

end encoding.json
end Perennial
