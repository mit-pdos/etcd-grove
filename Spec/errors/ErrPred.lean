/-
**`errOrNil E err`**: `err` is `nil` or satisfies `E`. The error position of the specs stated for any predicate `E` of a
non-nil error (p2-su-err, 2026-12-24): at `E := fmtErrorOk` it is `fmtErrorOkOrNil`, at `E := errReadable`
`errReadableOrNil`. Lean-first.
-/
module

public import Spec.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] {GF : BundledGFunctors}

/-- `err` is `nil`, or `E err`. -/
def errOrNil (E : GoInterface → IProp GF) : GoInterface → IProp GF
  | .nil => iprop(True)
  | .ok ii => E (.ok ii)

instance errOrNil_persistent (E : GoInterface → IProp GF) [h : ∀ e, Persistent (E e)] (err : GoInterface) :
    Persistent (errOrNil E err) := by
  cases err <;> unfold errOrNil <;> infer_instance

theorem errOrNil_nil (E : GoInterface → IProp GF) : ⊢ errOrNil E GoInterface.nil := by
  unfold errOrNil; itrivial

theorem errOrNil_of (E : GoInterface → IProp GF) (err : GoInterface) : E err ⊢ errOrNil E err := by
  cases err with
  | nil => unfold errOrNil; iintro -; itrivial
  | ok ii => exact .rfl

theorem errOrNil_ne (E : GoInterface → IProp GF) (err : GoInterface) (h : err ≠ GoInterface.nil) :
    errOrNil E err ⊢ E err := by
  cases err with
  | nil => exact absurd rfl h
  | ok ii => exact .rfl

variable [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem errOrNil_fmtErrorOk (err : GoInterface) : errOrNil (fmtErrorOk (GF := GF) (hG := hG)) err = fmtErrorOkOrNil err := rfl

theorem errOrNil_errReadable (err : GoInterface) : errOrNil (errReadable (GF := GF) (hG := hG)) err = errReadableOrNil err := rfl

end defs

end EtcdGrove
end Perennial
