/-
**An error a program can read** (p2-su-err, 2026-12-24; ledger 2026-12-24, "`NewServer`'s error can be read"): what
etcd's `main` does with the error `embed.StartEtcd` gives back (`server/etcdmain/etcd.go:130-155`):

* `err.Error()`;
* `errors.AsType[*DiscoveryError](err)`. Go's `asType` (`errors/wrap.go`) walks `err`'s tree itself: on each error the
  type assertion `err.(E)`, its method `As(any) bool` if it has one, then its `Unwrap() error` (the loop) or
  `Unwrap() []error` (a recursion over the slice). It never calls `errors.As` or `Is` on a wrapped error, so the
  premise is a tree of those methods (Perennial's `isErrorTree`), as `errTreeTerm` is for `errors.Is`;
* `zap.Error(err)` in `lg.Fatal`. Making the field calls nothing. A core that is enabled writes it by `encodeError`
  (`zap/zapcore/error.go`): `err.Error()`, then `err.Errors()` if the type has `Errors() []error` (multierr's), or
  `fmt.Sprintf("%+v", err)` if it is a `fmt.Formatter`. `errReadable` says that its type has neither, so `Error()` is
  all that is called.

`errTreeAs e` is the tree part, at every pointer target type `*X`. Lean-first.
-/
module

public import Spec.fmt.ErrorOk
public import Perennial.Proof.errors.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **For every pointer type `*X`, `e` is in a tree that `errors.AsType[*X]` walks to its end** (persistent). -/
def errTreeAs (e : GoInterface) : IProp GF :=
  iprop(□ ∀ X : go.GoType, ∃ S : GoError → Prop,
    _root_.Perennial.errors.isErrorTree (GF := GF) S Loc (go.GoType.PointerType X) ∗ ⌜S e⌝)

instance errTreeAs_persistent (e : GoInterface) : Persistent (errTreeAs (GF := GF) e) := by
  unfold errTreeAs; infer_instance

/-- **`err` is an error a program can read** (persistent; see the file header): not `nil`; `Error()` returns a string
and its type has no `Format` (`fmtErrorOk`); its type has no `Errors() []error`; `errors.AsType` at a pointer type
returns on it. -/
def errReadable : GoInterface → IProp GF
  | .nil => iprop(False)
  | .ok ii => iprop(fmtErrorOk (.ok ii) ∗
      ⌜methodSet ii.ty !! go!"Errors" ≠ some (go.Signature [] false [go.GoType.SliceType go.error])⌝ ∗
      errTreeAs (.ok ii))

instance errReadable_persistent (err : GoInterface) : Persistent (errReadable (GF := GF) err) := by
  cases err <;> unfold errReadable <;> infer_instance

/-- `err` is `nil` or `errReadable`. -/
def errReadableOrNil : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => errReadable (.ok ii)

instance errReadableOrNil_persistent (err : GoInterface) : Persistent (errReadableOrNil (GF := GF) err) := by
  cases err <;> unfold errReadableOrNil <;> infer_instance

theorem errReadable_intro (ii : GoInterfaceOk)
    (h : methodSet ii.ty !! go!"Errors" ≠ some (go.Signature [] false [go.GoType.SliceType go.error])) :
    fmtErrorOk (GF := GF) (.ok ii) ∗ errTreeAs (.ok ii) ⊢ errReadable (.ok ii) := by
  iintro ⟨#H1, #H2⟩
  unfold errReadable
  isplitr
  · iexact H1
  isplitr
  · ipureintro; exact h
  · iexact H2

theorem errReadable_ne (err : GoInterface) : errReadable (GF := GF) err ⊢ ⌜err ≠ GoInterface.nil⌝ := by
  cases err with
  | nil => unfold errReadable; iintro %h; exact h.elim
  | ok ii => iintro -; ipureintro; exact fun h => nomatch h

theorem errReadable_fmtErrorOk (err : GoInterface) : errReadable (GF := GF) err ⊢ fmtErrorOk err := by
  cases err with
  | nil => unfold errReadable; iintro %h; exact h.elim
  | ok ii => unfold errReadable; iintro ⟨#H, -⟩; iexact H

theorem errReadable_tree (err : GoInterface) : errReadable (GF := GF) err ⊢ errTreeAs err := by
  cases err with
  | nil => unfold errReadable; iintro %h; exact h.elim
  | ok ii => unfold errReadable; iintro ⟨-, -, #H⟩; iexact H

theorem errReadableOrNil_ne (err : GoInterface) (h : err ≠ GoInterface.nil) :
    errReadableOrNil (GF := GF) err ⊢ errReadable err := by
  cases err with
  | nil => exact absurd rfl h
  | ok ii => exact .rfl

theorem errReadableOrNil_of (err : GoInterface) : errReadable (GF := GF) err ⊢ errReadableOrNil err := by
  cases err with
  | nil => unfold errReadableOrNil; iintro -; itrivial
  | ok ii => exact .rfl

theorem errReadableOrNil_nil : ⊢ errReadableOrNil (GF := GF) GoInterface.nil := by
  unfold errReadableOrNil; itrivial

theorem errReadableOrNil_fmt (err : GoInterface) :
    errReadableOrNil (GF := GF) err ⊢ fmtErrorOkOrNil err := by
  cases err with
  | nil => unfold fmtErrorOkOrNil; iintro -; itrivial
  | ok ii => exact errReadable_fmtErrorOk (.ok ii)

end defs

end EtcdGrove
end Perennial
