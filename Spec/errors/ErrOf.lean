/-
**The predicates of a returned error a start-up spec is stated for** (p2-su-err, 2026-12-24): `errNe` ("the error is not
`nil`", what the specs of `etcdserver`'s bootstrap said until then) and `errReadable` (a program can read it,
`Spec/errors/ErrReadable.lean`) are the two instances. A spec `X.specErr Er` is the text of `X.spec` with `Er err` in the
place of `⌜err ≠ nil⌝`: at `errNe` it is `X.spec` by definition, so one proof gives both.

* `ErrAny Er`: what a function that makes an error itself needs: `Er` holds of every readable error.
* `ErrWraps E Er`: what a function that returns a callee's error, or wraps it with `%w`, needs: `Er` holds of it when `E`
  holds of the callee's.
-/
module

public import Spec.errors.ErrPred
public import Spec.fmt.ErrorfWraps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] {GF : BundledGFunctors}

/-- The error is not `nil`. -/
abbrev errNe (err : GoInterface) : IProp GF := iprop(⌜err ≠ GoInterface.nil⌝)

variable [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `Er` is of a non-`nil` error, and holds of every readable one. -/
class ErrAny (Er : GoInterface → IProp GF) : Prop where
  pers : ∀ e, Persistent (Er e)
  ne : ∀ e, Er e ⊢ ⌜e ≠ GoInterface.nil⌝
  readable : ∀ e, errReadable e ⊢ Er e

attribute [instance] ErrAny.pers

/-- `Er` holds of an error `E` holds of, and of a `*fmt.wrapError` of one. -/
class ErrWraps (E Er : GoInterface → IProp GF) : Prop where
  inj : ∀ e, E e ⊢ Er e
  wraps : ∀ (w : GoInterfaceOk) (c : GoInterface), fmt.wrapsTo w c ∗ errOk w ∗ E c ⊢ Er (GoInterface.ok w)

instance errAny_errNe : ErrAny (errNe (GF := GF)) where
  pers := fun _ => inferInstance
  ne := fun _ => .rfl
  readable := errReadable_ne

instance errAny_errReadable : ErrAny (errReadable (GF := GF) (hG := hG)) where
  pers := inferInstance
  ne := errReadable_ne
  readable := fun _ => .rfl

instance errWraps_errNe : ErrWraps (fmtErrorOk (GF := GF) (hG := hG)) errNe where
  inj := by
    intro e
    cases e with
    | nil => unfold fmtErrorOk; iintro H; icases H with ⟨⟩
    | ok ii => iintro -; ipureintro; intro h; cases h
  wraps := by intro w c; iintro -; ipureintro; intro h; cases h

theorem errOrNil_errNe (err : GoInterface) : ⊢ errOrNil (errNe (GF := GF)) err := by
  cases err with
  | nil => iapply errOrNil_nil
  | ok ii => iapply errOrNil_of; ipureintro; intro h; cases h

end defs

end EtcdGrove
end Perennial
