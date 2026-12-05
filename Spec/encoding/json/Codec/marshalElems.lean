/-
`marshalElems(v)` (the encoding/json model's marshal element dispatch, `model.go`; #85 M1,
2026-12-04):
* where it takes no route (`marshalElemsNone`: `v`'s dynamic type is not a slice of a `*E` with the
  generated `JSONModelMarshalPtr`): it returns `false`, a nil slice and a nil error, having done
  nothing, and `Marshal` and `Encoder.Encode` go on to the registered codec;
* the slice route, `v` a `[]*T` (`s`, holding the pointers `es.map Prod.fst`) where `*T` has the
  generated method: it returns `true`, a nil error and fresh bytes `sliceBytes s (es.map Prod.snd)`
  (`null` for a nil slice, else `[`, the elements' encodings separated by `,`, `]`), each element a
  nil pointer encoded `null` or a non-nil one whose method gives its bytes (`elemPre`), the slice and
  the elements' resources given back.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.MarshalElemsDefs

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
abbrev marshalElems.spec : Prop :=
  (∀ (v : GoInterface), marshalElemsNone (GF := GF) v →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
      (App (Val (@! encoding.json.marshalElems)) (Val #v))
    {{ RET (PairV (PairV #false #(slice.nil : GoSlice)) #(interface.nil : GoInterface)); True }}) ∧
  (∀ (T : go.GoType) (s : GoSlice) (dq : DFrac) (es : List (Loc × List w8))
      (R : Nat → IProp GF),
    go.typeSetContains (go.PointerType T) encoding.json.modelMarshalerPtr.ty = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ s ↦*{dq} (es.map Prod.fst) ∗
        [∗list] i ↦ e ∈ es, elemPre T e.1 e.2 (R i) }}
      (App (Val (@! encoding.json.marshalElems))
        (Val #(interface.mkOk (go.SliceType (go.PointerType T)) #s)))
    {{ (b : GoSlice), RET (PairV (PairV #true #b) #(interface.nil : GoInterface));
        b ↦* sliceBytes s (es.map Prod.snd) ∗ ownSliceCap w8 b (DFrac.own 1) ∗
        s ↦*{dq} (es.map Prod.fst) ∗ [∗list] i ↦ e ∈ es, elemPre T e.1 e.2 (R i) }})

end spec

end encoding.json
end Perennial
