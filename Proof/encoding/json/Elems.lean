/-
The vocabulary of the encoding/json model's element routes (`model.go`, "The element dispatch",
`notes/json-model.md`): a target `**T` or a slice of `*T` where `*T` has jsongen's generated methods
(`modelElem`), decoded as Go's reflection does, each `T` by `*T`'s `JSONModelUnmarshal`. A defs
module (`Spec/encoding/json/Codec/{unmarshalPtr,unmarshalElems,Unmarshal}.lean` are written in it).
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

/-- The model's `isNull`: the first byte after the leading whitespace is `n` (of one valid JSON
value, `null`). -/
def isNullB (bs : List w8) : Bool := decide (bs[leadSpace bs]? = some (W8 110))

/-- The scanner `F` finds a value only in bytes with a byte that is not whitespace (`jsoncodec.Scan`
returns More on whitespace alone): so a valid input's first value byte is in bounds. -/
def scanNonSpace (F : List w8 → Bool → w64 × w64) : Prop :=
  ∀ bs : List w8, (F bs true).1 = W64 0 → leadSpace bs < bs.length

theorem leadSpace_lt_of_valid {F : List w8 → Bool → w64 × w64} (hF : scanNonSpace F)
    {bs : List w8} (h : models_lab.jsoncodec.jsonValid F bs) : leadSpace bs < bs.length :=
  hF bs h.1

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

/-- **`*T`'s generated methods as the element routes call them** (persistent): at every `*T`,
its `JSONModelScan` computes the scanner `F` and its `JSONModelUnmarshal` meets the contract `J`
(as `typeCodecOk`'s third part; a theorem of `T`'s package). -/
def elemOk (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64)
    (T : go.GoType) : IProp GF :=
  iprop(□ ((∀ l : Loc, models_lab.jsoncodec.scanOk F
        (methods (go.PointerType T) go!"JSONModelScan" #l)) ∗
    (∀ l : Loc, unmarshalAt J F #(methods (go.PointerType T) go!"JSONModelUnmarshal" #l)
        (interface.mkOk (go.PointerType T) #l))))

instance elemOk_persistent J F T : Persistent (elemOk (GF := GF) J F T) := by
  unfold elemOk; infer_instance

/-- **The deposit for decoding `bs` into a pointer variable holding `p0 : *T`** (the model's
`unmarshalPtr`, Go's `makePointerArshaler`): `J`'s deposit at `p0`, whose outcome is `Ψ p0`; for a
nil `p0`, at the new zero `T` at any `p` the decoder allocates, with outcome `Ψ p`. -/
def ptrDec (J : models_lab.jsoncodec.JsonCodec GF) {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] (T : go.GoType) [IntoValTyped (GF := GF) V T] (bs : List w8)
    (p0 : Loc) (Ψ : Loc → Bool → IProp GF) : IProp GF :=
  if p0 = null then
    iprop(∀ p : Loc, p ↦ zero_val V -∗ J.dec bs (interface.mkOk (go.PointerType T) #p) (Ψ p))
  else J.dec bs (interface.mkOk (go.PointerType T) #p0) (Ψ p0)

/-- **What decoding `bs` into the pointer variable `q` (holding `p0`) leaves**, with error `err`:
for `null`, no error, `q` nil and the deposit back; else `q` holds `p` (`p0`, or the new `T` if
`p0` was nil), and as `unmarshalAt` says, `J`'s outcome `Ψ p ok` on valid bytes (`err` nil exactly
when `ok`), or an error with `J`'s deposit back. -/
def ptrRet (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64) {V : Type}
    [ZeroVal V] [TypedPointsto (GF := GF) V] (T : go.GoType) [IntoValTyped (GF := GF) V T]
    (bs : List w8) (q p0 : Loc) (Ψ : Loc → Bool → IProp GF) (err : GoInterface) : IProp GF :=
  if isNullB bs then
    iprop(⌜err = interface.nil⌝ ∗ q ↦ (null : Loc) ∗ ptrDec (V := V) J T bs p0 Ψ)
  else
    iprop(∃ p : Loc, q ↦ p ∗ ⌜p0 ≠ null → p = p0⌝ ∗
      ((⌜models_lab.jsoncodec.jsonValid F bs⌝ ∗ ∃ ok, ⌜err = interface.nil ↔ ok = true⌝ ∗
          Ψ p ok) ∨
       (⌜¬ models_lab.jsoncodec.jsonValid F bs ∧ err ≠ interface.nil⌝ ∗
          J.dec bs (interface.mkOk (go.PointerType T) #p) (Ψ p))))

/-- **What `Unmarshal(data, q)` of a `**T` leaves** (and the element dispatch of one): bytes that
are not one valid JSON value are a syntax error, with nothing changed; valid ones are decoded into
`*q` (`ptrRet`). -/
def ptrUnmarshalRet (J : models_lab.jsoncodec.JsonCodec GF) (F : List w8 → Bool → w64 × w64)
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (T : go.GoType)
    [IntoValTyped (GF := GF) V T] (bs : List w8) (q p0 : Loc) (Ψ : Loc → Bool → IProp GF)
    (err : GoInterface) : IProp GF :=
  if models_lab.jsoncodec.jsonValid F bs then ptrRet (V := V) J F T bs q p0 Ψ err
  else iprop(⌜err ≠ interface.nil⌝ ∗ q ↦ p0 ∗ ptrDec (V := V) J T bs p0 Ψ)

end defs

end encoding.json
end Perennial
