/-
`json.Unmarshal(data, ptr)` over the encoding/json model's registered codec (mit-pdos/etcd-grove#24,
item 1): the general spec, which the kits take as a hypothesis while the model's bodies are opaque
(vr's `encoding.json.Unmarshal.spec`, the lab's `Harness/Proof/encoding/json/Valid.lean`, moved here
with the registry generic in the codec's functions `fm`, `fu`: a kit's `codecSet ∗ kitCodecOk F` is
`codecSetWith fm fu ∗ codecOkWith F fm fu` at its generated functions). Since #24 J2/J3
(2026-11-23), with the per-type dispatch and the contract `J` explicit (`unmarshalVia J F ptr`,
whose codec case is the former `codecSetWith fm fu ∗ codecOkWith F fm fu`), proved over the model's
`Unmarshal` (`Proof/encoding/json/Codec/Unmarshal.lean`). The main tree's per-shape trust boundary
(`EtcdGrove.encoding.json.Unmarshal.spec`, a `*ConfigChangeContext`) is to become a lemma of it.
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
variable [encoding.json.Assumptions]

/-- `Unmarshal(data, ptr)`: by `ptr`'s dynamic type's method set, its `JSONModelUnmarshal` (jsongen's
same-package method), else the registered codec (`unmarshalVia J F ptr`: the route's contract `J`,
the scanner `F`): on valid JSON (`jsonValid F bs`), `J`'s decoding (`J.dec`; `err` is nil exactly
when it decoded); else a syntax error (non-nil), with nothing decoded (`unmarshalRet`).
And the element dispatch's pointer route (2026-12-04, `notes/json-model.md`): a `**T` (`q`, holding
`p0`) where `*T` has the generated methods (`elemOk J F T`, at every `*T`) and `T` is a defined
type: bytes that are not one valid JSON value are a syntax error with nothing changed; else `null`
sets `*q` to nil, and any other value is decoded into `*q` (a new zero `T` if it is nil) by
`*T`'s `JSONModelUnmarshal` (`ptrDec`, `ptrUnmarshalRet`).
And its slice route (`.3`, 2026-12-04): into a **nil** `*[]*T` (`q`), `*T` as above with the scanner
`jsoncodec.Scan`: bytes that are not one valid JSON value are a syntax error with `q` nil and the
deposits back; `null` leaves `q` nil; a value that is not an array is an error with `q` nil; an
array sets `*q` to a slice of one `*T` per element, each a new `T` decoded by `*T`'s
`JSONModelUnmarshal` (one deposit per non-null element, `elemDecs`) or nil for `null`, the error nil
exactly when every element decoded (`sliceUnmarshalRet`). Into a non-nil slice the model decodes
into the old elements in place: not stated. -/
abbrev Unmarshal.spec : Prop :=
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) (data : GoSlice)
      (dq : DFrac) (bs : List w8) (ptr : GoInterface) (Ψ : Bool → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ unmarshalVia J F ptr ∗
        data ↦*{dq} bs ∗ J.dec bs ptr Ψ }}
      (App (App (Val (@! encoding.json.Unmarshal)) (Val #data)) (Val #ptr))
    {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗ unmarshalRet J F bs ptr Ψ err }}) ∧
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) {V : Type}
      [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType} [IntoValTyped (GF := GF) V T]
      (q p0 : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (Ψ : Loc → Bool → IProp GF),
    go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
    go.identByName (go.PointerType T) = true → scanNonSpace F →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J F T ∗ q ↦ p0 ∗
        data ↦*{dq} bs ∗ ptrDec (V := V) J T bs p0 Ψ }}
      (App (App (Val (@! encoding.json.Unmarshal)) (Val #data))
        (Val #(interface.mkOk (go.PointerType (go.PointerType T)) #q)))
    {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
        ptrUnmarshalRet (V := V) J F T bs q p0 Ψ err }}) ∧
  (∀ (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
      {T : go.GoType} [IntoValTyped (GF := GF) V T] (q : Loc) (data : GoSlice) (dq : DFrac)
      (bs : List w8) (Ψ : List w8 → Loc → Bool → IProp GF),
    go.typeSetContains (go.PointerType T) encoding.json.modelElem.ty = true →
    go.identByName (go.PointerType T) = true →
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ elemOk J JsonScan.scanF T ∗
        q ↦ (slice.nil : GoSlice) ∗ data ↦*{dq} bs ∗
        elemDecs (V := V) J T ((arrElems bs).getD []) Ψ }}
      (App (App (Val (@! encoding.json.Unmarshal)) (Val #data))
        (Val #(interface.mkOk (go.PointerType (go.SliceType (go.PointerType T))) #q)))
    {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
        sliceUnmarshalRet (V := V) J T bs q Ψ err }})

end spec

end encoding.json
end Perennial
