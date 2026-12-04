/-
`unmarshalElems(data, v)` (the encoding/json model's element dispatch, `model.go`,
`notes/json-model.md`):
* where it takes no route (`elemsNone`: no `*E` with the generated methods to decode through): it
  returns `false` and a nil error, having done nothing, and `Unmarshal` and `Decoder.Decode` go on
  to the registered codec;
* the pointer route, `v` a `**T` (`q`, holding `p0`) where `*T` has the generated methods
  (`elemOk J F T`) and `T` is a defined type: it returns `true` and, for bytes that are not one valid
  JSON value, a syntax error with nothing changed, else `*q` decoded (`unmarshalPtr`'s
  `ptrRet`): `ptrUnmarshalRet`. The scanner finds values only in bytes with a byte that is not
  whitespace (`scanNonSpace F`, true of `jsoncodec.Scan`);
* the slice route, `v` a `*[]*T` (`q`) holding a **nil** slice, `*T` as above with the scanner
  `jsoncodec.Scan`: it returns `true` and, for bytes that are not one valid JSON value, a syntax
  error with `q` nil and the deposits back, else `unmarshalSlice`'s `sliceRet`
  (`sliceUnmarshalRet`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.SliceElems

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
  (∀ (data : GoSlice) (ptr : GoInterface), elemsNone (GF := GF) ptr →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json }}
      (App (App (Val (@! encoding.json.unmarshalElems)) (Val #data)) (Val #ptr))
    {{ RET (PairV #false #(interface.nil : GoInterface)); True }}) ∧
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) {V : Type}
      [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType} [IntoValTyped (GF := GF) V T]
      (q p0 : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (Ψ : Loc → Bool → IProp GF),
    go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
    go.identByName (go.PointerType T) = true → scanNonSpace F →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J F T ∗ q ↦ p0 ∗
        data ↦*{dq} bs ∗ ptrDec (V := V) J T bs p0 Ψ }}
      (App (App (Val (@! encoding.json.unmarshalElems)) (Val #data))
        (Val #(interface.mkOk (go.PointerType (go.PointerType T)) #q)))
    {{ (err : GoInterface), RET (PairV #true #err); data ↦*{dq} bs ∗
        ptrUnmarshalRet (V := V) J F T bs q p0 Ψ err }}) ∧
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
      {T : go.GoType} [IntoValTyped (GF := GF) V T] (q : Loc) (data : GoSlice) (dq : DFrac)
      (bs : List w8) (Ψ : List w8 → Loc → Bool → IProp GF),
    go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
    go.identByName (go.PointerType T) = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J JsonScan.scanF T ∗
        q ↦ (slice.nil : GoSlice) ∗ data ↦*{dq} bs ∗
        elemDecs (V := V) J T ((arrElems bs).getD []) Ψ }}
      (App (App (Val (@! encoding.json.unmarshalElems)) (Val #data))
        (Val #(interface.mkOk (go.PointerType (go.SliceType (go.PointerType T))) #q)))
    {{ (err : GoInterface), RET (PairV #true #err); data ↦*{dq} bs ∗
        sliceUnmarshalRet (V := V) J T bs q Ψ err }})

end spec

end encoding.json
end Perennial
