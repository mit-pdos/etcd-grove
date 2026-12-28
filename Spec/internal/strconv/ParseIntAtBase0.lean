/-
`internal.strconv.ParseInt(s, 0, 64)`, base 0 (the base is read from `s`'s prefix), of the decimal text of a number that is
not negative: the number. Perennial's spec covers the bases 2 to 36 only; the `flag` package's `int64Value.Set` calls it
with base 0. Lean-first (`--quota-backend-bytes` on the command line, 2026-12-27).
-/
module

public import Perennial.Proof.internal.strconv.ParseUintBasics
public import Perennial.Proof.internal.strconv.FormatBasics
public import Perennial.Spec.internal.strconv.ParseInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- See the file header. -/
abbrev internal.strconv.ParseInt.specAtBase0 : Prop :=
  ∀ (n : w64), 0 ≤ sint.Z n →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (App (Val (@! ParseInt)) (Val #(internal.strconv.fmtInt n (W64 10)))) (Val #(W64 0))) (Val #(W64 64)))
    {{ RET (PairV #n #GoInterface.nil); True }}

end spec

end Perennial
