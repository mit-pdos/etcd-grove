/-
`ptrCodec(t)` (the encoding/json model's, `model.go`: the element dispatch, `notes/json-model.md`)
at the type `T` of `t`: `nil`, `false` unless `T` is a pointer `*E` with the generated methods; for
an unnamed `*E` with them, a new `*E` (`elemCodec(E)`) and `true`. (A named pointer type is not
stated: the reflect model's `Value.Interface` has no spec at one.)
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

/-- See the file header: a `T` of another kind; an unnamed `*E` without the methods; with them. -/
abbrev ptrCodec.spec : Prop :=
  (∀ (T uT : go.GoType) [T ↓u uT] [go.NotLayoutModelled T] (k : Nat),
    go.kindOf uT = some k → k ≠ 22 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
      (App (Val (@! encoding.json.ptrCodec))
        (Val #(interface.mkOk reflect.rtype.ty #(reflect.rtype.mk (go.tok T)))))
    {{ RET (PairV #(interface.nil : GoInterface) #false); True }}) ∧
  (∀ (E : go.GoType),
    go.typeSetContains (go.PointerType E) encoding.json.modelElem.ty = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
      (App (Val (@! encoding.json.ptrCodec))
        (Val #(interface.mkOk reflect.rtype.ty #(reflect.rtype.mk (go.tok (go.PointerType E))))))
    {{ RET (PairV #(interface.nil : GoInterface) #false); True }}) ∧
  (∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {E : go.GoType}
    [IntoValTyped (GF := GF) V E],
    go.typeSetContains (go.PointerType E) encoding.json.modelElem.ty = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
      (App (Val (@! encoding.json.ptrCodec))
        (Val #(interface.mkOk reflect.rtype.ty #(reflect.rtype.mk (go.tok (go.PointerType E))))))
    {{ (p : Loc), RET (PairV #(interface.mkOk (go.PointerType E) #p) #true); p ↦ zero_val V }})

end spec

end encoding.json
end Perennial
