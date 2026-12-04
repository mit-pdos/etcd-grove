/-
The vocabulary of the encoding/json model's slice route (`model.go`, `unmarshalSlice`: a slice of
`*T` where `*T` has jsongen's generated methods, `notes/json-model.md`): the deposits for an array's
elements (`elemDecs`, one per non-null element, at the fresh `T` the decoder allocates for it), and
what decoding a valid input into a nil slice variable leaves (`sliceRet`), or any input
(`sliceUnmarshalRet`, `Unmarshal`'s). A defs module (`Spec/encoding/json/Codec/{unmarshalSlice,
unmarshalElems,Unmarshal}.lean` are written in it).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.encoding.json.ArrElems

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace encoding.json

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- **The deposit for one array element `e`** decoded into a nil `*T` slot: none for `null`, else
`ptrDec` at a nil pointer (`J`'s deposit at the new zero `T` at any `p`, outcome `Ψ e p`). -/
def elemDec (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] (T : go.GoType) [IntoValTyped (GF := GF) V T]
    (Ψ : List w8 → Loc → Bool → IProp GF) (e : List w8) : IProp GF :=
  if isNullB e then iprop(emp) else ptrDec (V := V) J T e null (Ψ e)

/-- **The deposits for an array's elements `es`**, one per element (`elemDec`). -/
def elemDecs (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] (T : go.GoType) [IntoValTyped (GF := GF) V T]
    (es : List (List w8)) (Ψ : List w8 → Loc → Bool → IProp GF) : IProp GF :=
  [∗list] e ∈ es, elemDec (V := V) J T Ψ e

/-- **What decoding the element `e` into its slot leaves**: the slot's pointer `lo.1` and whether it
decoded, `lo.2`: nil and true for `null`; else `J`'s outcome `Ψ e lo.1 lo.2` at the new `T`. -/
def elemRet (Ψ : List w8 → Loc → Bool → IProp GF) (e : List w8) (lo : Loc × Bool) : IProp GF :=
  if isNullB e then iprop(⌜lo.1 = null ∧ lo.2 = true⌝) else Ψ e lo.1 lo.2

/-- **What decoding the valid `bs` into the nil slice variable `q : *[]*T` leaves** (`unmarshalSlice`,
Go's `makeSliceArshaler`), with error `err`: for `null`, no error and `q` nil; for a value that is
not an array, an error and `q` nil; for an array of elements `es` (`arrElems bs`), `q` holds a
slice `s` (with its capacity) of one pointer per element, each element's outcome by `elemRet`, and
`err` nil exactly when every element decoded (the first element error is kept, decoding goes on). -/
def sliceRet (bs : List w8) (q : Loc) (Ψ : List w8 → Loc → Bool → IProp GF) (err : GoInterface) :
    IProp GF :=
  match arrElems bs with
  | none =>
    if isNullB bs then iprop(⌜err = interface.nil⌝ ∗ q ↦ (slice.nil : GoSlice))
    else iprop(⌜err ≠ interface.nil⌝ ∗ q ↦ (slice.nil : GoSlice))
  | some es =>
    iprop(∃ (s : GoSlice) (los : List (Loc × Bool)), q ↦ s ∗ s ↦* (los.map Prod.fst) ∗
      ownSliceCap Loc s (DFrac.own 1) ∗ ⌜err = interface.nil ↔ ∀ lo ∈ los, lo.2 = true⌝ ∗
      [∗list] e;lo ∈ es;los, elemRet Ψ e lo)

/-- **What `Unmarshal(data, q)` of a nil `*[]*T` leaves**: bytes that are not one valid JSON value
(by `jsoncodec.Scan`) are a syntax error, with `q` nil and the deposits back; valid ones are
decoded (`sliceRet`). -/
def sliceUnmarshalRet (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] (T : go.GoType) [IntoValTyped (GF := GF) V T] (bs : List w8)
    (q : Loc) (Ψ : List w8 → Loc → Bool → IProp GF) (err : GoInterface) : IProp GF :=
  if models_lab.jsoncodec.jsonValid JsonScan.scanF bs then sliceRet bs q Ψ err
  else iprop(⌜err ≠ interface.nil⌝ ∗ q ↦ (slice.nil : GoSlice) ∗
    elemDecs (V := V) J T ((arrElems bs).getD []) Ψ)

end defs

end encoding.json
end Perennial
