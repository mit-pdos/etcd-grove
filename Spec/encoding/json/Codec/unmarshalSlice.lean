/-
`unmarshalSlice(m, sv, data)` (the encoding/json model's element dispatch, `model.go`; Go's
`makeSliceArshaler`, `notes/json-model.md`) at `sv` the addressable `reflect.Value` of a **nil**
slice variable `q : *[]*T` (`Elem()` of a `*[]*T`), `m` a `*T` with the generated methods
(`elemOk J JsonScan.scanF T`), `T` a defined type, and `data` one valid JSON value: for `null`, `*q`
set to nil; for a value that is not an array, an error and `*q` nil; for an array, `*q` a slice of
one `*T` per element, each a new `T` decoded by `*T`'s `JSONModelUnmarshal` (or nil for `null`),
the first element error kept (`elemDecs`, `sliceRet`). Into a non-nil slice the model decodes into
the old elements in place; that case is not stated.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.SliceElems
public import Perennial.Proof.reflect.Values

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
abbrev unmarshalSlice.spec : Prop :=
  ∀ (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    {T : go.GoType} [IntoValTyped (GF := GF) V T] (pm : Loc) (sv : reflect.Value) (q : Loc)
    (data : GoSlice) (dq : DFrac) (bs : List w8) (Ψ : List w8 → Loc → Bool → IProp GF),
  reflect.reflElem sv (go.SliceType (go.PointerType T)) q →
  go.identByName (go.PointerType T) = true →
  go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
  models_lab.jsoncodec.jsonValid JsonScan.scanF bs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J JsonScan.scanF T ∗
      q ↦ (slice.nil : GoSlice) ∗ data ↦*{dq} bs ∗
      elemDecs (V := V) J T ((arrElems bs).getD []) Ψ }}
    (App (App (App (Val (@! encoding.json.unmarshalSlice))
      (Val #(interface.mkOk (go.PointerType T) #pm))) (Val #sv)) (Val #data))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗ sliceRet bs q Ψ err }}

end spec

end encoding.json
end Perennial
