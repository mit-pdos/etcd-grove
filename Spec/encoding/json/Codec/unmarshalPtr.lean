/-
`unmarshalPtr(pv, data)` (the encoding/json model's element dispatch, `model.go`; Go's
`makePointerArshaler`, `notes/json-model.md`) at `pv` the addressable `reflect.Value` of a pointer
variable `q : **T` (`Elem()` of a `**T`, or `Index(i)` of a slice of `*T`) holding `p0`, where `*T`
has the generated methods (`elemOk J F T`) and `T` is a defined type (`identByName`, as the reflect
model's `Set` needs): for `null`, `*q` set to nil; else a nil `*q` set to a new zero `T`, and the
bytes decoded into `*q` by `*T`'s `JSONModelUnmarshal`, under `J` (`ptrDec`, `ptrRet`). The bytes
need a byte that is not whitespace (`isNull` reads it). Its second part: `null` needs no deposit
(the slice route decodes a `null` element with none).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.Elems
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
abbrev unmarshalPtr.spec : Prop :=
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) {V : Type}
    [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType} [IntoValTyped (GF := GF) V T]
    (pv : reflect.Value) (q p0 : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8)
    (Ψ : Loc → Bool → IProp GF),
  reflect.reflElem pv (go.PointerType T) q → go.identByName (go.PointerType T) = true →
  go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
  leadSpace bs < bs.length →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J F T ∗ q ↦ p0 ∗
      data ↦*{dq} bs ∗ ptrDec (V := V) J T bs p0 Ψ }}
    (App (App (Val (@! encoding.json.unmarshalPtr)) (Val #pv)) (Val #data))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗ ptrRet (V := V) J F T bs q p0 Ψ err }}) ∧
  (∀ (T : go.GoType) (pv : reflect.Value) (q p0 : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8),
  reflect.reflElem pv (go.PointerType T) q → go.identByName (go.PointerType T) = true →
  leadSpace bs < bs.length → isNullB bs = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ q ↦ p0 ∗ data ↦*{dq} bs }}
    (App (App (Val (@! encoding.json.unmarshalPtr)) (Val #pv)) (Val #data))
  {{ RET #(interface.nil : GoInterface); data ↦*{dq} bs ∗ q ↦ (null : Loc) }})

end spec

end encoding.json
end Perennial
