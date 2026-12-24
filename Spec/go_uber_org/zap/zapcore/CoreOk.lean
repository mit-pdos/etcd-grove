/-
What zap's logger needs of its core and of the fields it is given (p2-su-zapfatal, 2026-12-24): `fatalOnly`, a core that logs
nothing below `FatalLevel`, and `fieldsOk`, fields a core that writes can encode (for `Fatal`, the one method that writes).
-/
module

public import GeneratedProof.go_uber_org.zap
public import Spec.fmt.ErrorOk
public import Perennial.Proof.fmt.Args

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-! ### The fields of an entry (p2-su-zap, 2026-12-24)

A core that writes encodes the fields it is given: `Field.AddTo` (`zapcore/field.go`) panics on a field of unknown
type (a zero `Field{}`) and on one whose `Interface` is not of its type's kind, calls `Error()` and `String()` of the
values in it, and reads the bytes it points to. So a caller that logs at an enabled level owes `fieldOk` of each field.
zap's constructors give it: `plainField` of a value field, `errorField`/`stringerField`/`bytesField` of the others. -/

/-- The field types `AddTo` encodes from `Integer` and `String` alone: `BoolType`, `DurationType`, the floats, the
integers, `StringType`, `NamespaceType` and `SkipType`. -/
def zapcore.plainTypes : List w8 :=
  [W8 4, W8 8, W8 9, W8 10, W8 11, W8 12, W8 13, W8 14, W8 15, W8 18, W8 19, W8 20, W8 21, W8 22, W8 24, W8 27]

/-- `f` holds its value itself: encoding it calls no method and reads no memory of the caller's. -/
def zapcore.plainField (f : zap.zapcore.Field) : Prop := f.Type' ∈ zapcore.plainTypes

/-- **An error zap can encode** (persistent; `zapcore/error.go`, `encodeError`): not nil; `Error()` returns a string;
its type has no `Format` method (`encodeError` would print it with `%+v`) and no `Errors() []error` (it would encode each). -/
def zapcore.errEncodable (err : GoInterface) : IProp GF :=
  iprop(fmtErrorOk err ∗ ⌜∀ ii, err = GoInterface.ok ii →
    methodSet ii.ty !! go!"Errors" ≠ some (go.Signature [] false [go.GoType.SliceType go.error])⌝)

instance zapcore.errEncodable_persistent (err : GoInterface) :
    Persistent (zapcore.errEncodable (GF := GF) err) := by
  unfold zapcore.errEncodable; infer_instance

/-- **`f` can be encoded, given the resources `R`** (persistent), lent for the call: a plain field; an error field whose error is
`errEncodable`; a `Stringer` field whose `String()` returns given `R`; a `ByteString`/`Binary` field whose bytes `R`
lends. No other field: not `Any` of a value zap reflects on, an object or array marshaler, a complex number, a `Time`, or an
unknown type. -/
def zapcore.fieldOk (R : IProp GF) (f : zap.zapcore.Field) : IProp GF :=
  iprop(⌜zapcore.plainField f⌝ ∨
    (⌜f.Type' = W8 26⌝ ∗ zapcore.errEncodable f.Interface') ∨
    (⌜f.Type' = W8 25⌝ ∗ ∃ ii : GoInterfaceOk, ⌜f.Interface' = GoInterface.ok ii ∧
        methodSet ii.ty !! go!"String" = some fmt.noArgStringSig⌝ ∗
      □ ∀ Φ : val → IProp GF, R -∗ ▷ (∀ s : GoString, R -∗ Φ #s) -∗
        WP (App (Val #(methods ii.ty go!"String" ii.v)) (Val #())) {{ Φ }}) ∨
    (⌜f.Type' = W8 3 ∨ f.Type' = W8 5⌝ ∗ ∃ (sl : GoSlice) (bs : List w8),
      ⌜f.Interface' = interface.mkOk (go.GoType.SliceType go.byte) #sl⌝ ∗
      □ (R -∗ ∃ dq : DFrac, sl ↦*{dq} bs ∗ (sl ↦*{dq} bs -∗ R))))

instance zapcore.fieldOk_persistent (R : IProp GF) (f : zap.zapcore.Field) :
    Persistent (zapcore.fieldOk (GF := GF) R f) := by
  unfold zapcore.fieldOk; infer_instance

/-- **The argument slice `fields` of a logging call**: it holds `fs`, each of them `fieldOk` given `R`, and `R` is lent. -/
def zapcore.fieldsOk (R : IProp GF) (dq : DFrac) (fields : GoSlice) (fs : List zap.zapcore.Field) : IProp GF :=
  iprop(fields ↦*{dq} fs ∗ R ∗ [∗list] f ∈ fs, zapcore.fieldOk R f)

/-- What `zap.Error(err)` makes: `Skip()` of a nil error. -/
def zapcore.errorField (key : GoString) (err : GoInterface) : zap.zapcore.Field :=
  match err with
  | .nil => zap.zapcore.Field.mk go!"" (W8 27) (W64 0) go!"" GoInterface.nil
  | .ok ii => zap.zapcore.Field.mk key (W8 26) (W64 0) go!"" (GoInterface.ok ii)

theorem zapcore.fieldOk_plain (R : IProp GF) (f : zap.zapcore.Field) (h : zapcore.plainField f) :
    ⊢ zapcore.fieldOk (GF := GF) R f := by
  unfold zapcore.fieldOk; ileft; ipureintro; exact h

theorem zapcore.fieldOk_error_nil (R : IProp GF) (key : GoString) :
    ⊢ zapcore.fieldOk (GF := GF) R (zapcore.errorField key GoInterface.nil) :=
  zapcore.fieldOk_plain R _ (by simp [zapcore.plainField, zapcore.errorField, zapcore.plainTypes])

theorem zapcore.fieldOk_error (R : IProp GF) (key : GoString) (err : GoInterface) :
    zapcore.errEncodable err ⊢ zapcore.fieldOk (GF := GF) R (zapcore.errorField key err) := by
  cases err with
  | nil => iintro -; iapply zapcore.fieldOk_error_nil
  | ok ii =>
    iintro #H
    unfold zapcore.fieldOk
    iright; ileft
    isplitr
    · ipureintro; rfl
    · unfold zapcore.errorField; iexact H

/-- A `Stringer` field whose `String()` returns. -/
theorem zapcore.fieldOk_stringer (f : zap.zapcore.Field) (ii : GoInterfaceOk) (ht : f.Type' = W8 25)
    (hi : f.Interface' = GoInterface.ok ii) (hm : methodSet ii.ty !! go!"String" = some fmt.noArgStringSig) :
    □ ({{ True }} (App (Val #(methods ii.ty go!"String" ii.v)) (Val #())) {{ (s : GoString), RET #s; True }}) ⊢
      zapcore.fieldOk (GF := GF) iprop(True) f := by
  unfold zapcore.fieldOk
  iintro #H
  iright; iright; ileft
  isplitr
  · ipureintro; exact ht
  iexists ii
  isplitr
  · ipureintro; exact ⟨hi, hm⟩
  iintro !> %Φ - HΦ
  wp_apply H as %s -
  iapply HΦ; itrivial

/-- A call without fields. -/
theorem zapcore.fieldsOk_nil : ⊢ zapcore.fieldsOk (GF := GF) iprop(True) (DFrac.own 1) slice.nil [] := by
  unfold zapcore.fieldsOk
  isplitl []
  · iapply ownSlice_nil
  isplitl []
  · itrivial
  iapply BigSepL.bigSepL_nil.2
  itrivial

/-- A call whose fields need nothing of the caller. -/
theorem zapcore.fieldsOk_lit (sl : GoSlice) (dq : DFrac) (fs : List zap.zapcore.Field) :
    sl ↦*{dq} fs ∗ ([∗list] f ∈ fs, zapcore.fieldOk (GF := GF) iprop(True) f) ⊢ zapcore.fieldsOk iprop(True) dq sl fs := by
  unfold zapcore.fieldsOk
  iintro ⟨Hs, Hf⟩
  iframe

theorem zapcore.fieldsLit_nil : ⊢ [∗list] f ∈ ([] : List zap.zapcore.Field), zapcore.fieldOk (GF := GF) iprop(True) f := by
  iapply BigSepL.bigSepL_nil.2
  itrivial

theorem zapcore.fieldsLit_cons (f : zap.zapcore.Field) (fs : List zap.zapcore.Field) :
    zapcore.fieldOk (GF := GF) iprop(True) f ∗ ([∗list] f ∈ fs, zapcore.fieldOk (GF := GF) iprop(True) f) ⊢
      [∗list] f ∈ f :: fs, zapcore.fieldOk (GF := GF) iprop(True) f :=
  (BigSepL.bigSepL_cons (Φ := fun _ f => zapcore.fieldOk (GF := GF) iprop(True) f)).2

/-- `zap_fields_ok H` proves the `fieldsOk` of a call from the slice `H` of its field literal: a field whose constructor's spec gave
`plainField f`, one `zap.Error(err)` made of an `err` known `errEncodable`, or one the context has `fieldOk` of. -/
syntax "zap_fields_ok " ident : tactic
macro_rules
  | `(tactic| zap_fields_ok $h) => `(tactic|
      (iapply zapcore.fieldsOk_lit
       isplitl [$h]
       · iexact $h
       repeat (iapply zapcore.fieldsLit_cons
               isplitr
               · first
                 | (iapply zapcore.fieldOk_plain; assumption)
                 | (iapply zapcore.fieldOk_error_nil)
                 | (iapply zapcore.fieldOk_error; iframe #; done)
                 | (iframe #; done))
       iapply zapcore.fieldsLit_nil))

/-! ### The core -/

/-- **`core` logs nothing at level `w`** (persistent): `Enabled(w)` is false, and `Check` of a new entry at `w` returns nil, so
nothing is encoded or written. `nopCore`, at every level; a core whose level is above `w`. -/
def zapcore.silentAt (w : w8) (core : GoInterface) : IProp GF :=
  iprop(∃ ci : GoInterfaceOk, ⌜core = GoInterface.ok ci⌝ ∗
    {{ True }} (App (Val #(methods ci.ty go!"Enabled" ci.v)) (Val #w)) {{ RET #false; True }} ∗
    ∀ ent : zap.zapcore.Entry, ⌜ent.Level' = w⌝ -∗
      {{ True }} (App (App (Val #(methods ci.ty go!"Check" ci.v)) (Val #ent)) (Val #null)) {{ RET #(null : Loc); True }})

instance zapcore.silentAt_persistent (w : w8) (core : GoInterface) : Persistent (zapcore.silentAt (GF := GF) w core) := by
  unfold zapcore.silentAt; infer_instance

theorem zapcore.silentAt_ok (w : w8) (core : GoInterface) :
    zapcore.silentAt (GF := GF) w core ⊢ ⌜∃ ci : GoInterfaceOk, core = GoInterface.ok ci⌝ := by
  unfold zapcore.silentAt
  iintro ⟨%ci, %h, -⟩
  ipureintro; exact ⟨ci, h⟩

/-- The two methods, of a core known to be a non-nil interface. -/
theorem zapcore.silentAt_wp {w : w8} {ci : GoInterfaceOk} :
    zapcore.silentAt (GF := GF) w (GoInterface.ok ci) ⊢
      {{ True }} (App (Val #(methods ci.ty go!"Enabled" ci.v)) (Val #w)) {{ RET #false; True }} ∗
      ∀ ent : zap.zapcore.Entry, ⌜ent.Level' = w⌝ -∗
        {{ True }} (App (App (Val #(methods ci.ty go!"Check" ci.v)) (Val #ent)) (Val #null)) {{ RET #(null : Loc); True }} := by
  unfold zapcore.silentAt
  iintro ⟨%ci', %h, #H⟩
  cases h
  iexact H

/-- **`core` logs nothing below `FatalLevel`** (5; persistent): `nopCore`, and the core of a logger configured at `fatal`. -/
def zapcore.fatalOnly (core : GoInterface) : IProp GF :=
  iprop(∀ w : w8, ⌜sint.Z w < 5⌝ -∗ zapcore.silentAt w core)

instance zapcore.fatalOnly_persistent (core : GoInterface) : Persistent (zapcore.fatalOnly (GF := GF) core) := by
  unfold zapcore.fatalOnly; infer_instance

end defs

end EtcdGrove
end Perennial
