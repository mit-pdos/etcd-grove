/-
`internal.strconv.ParseUint(s, 0, 64)`, base 0 (the base is read from `s`'s prefix), of a number's decimal text: the number.
Perennial's spec covers the bases 2 to 36 only; the `flag` package's integer values call it with base 0.
Lean-first (real start-up, 2026-12-24).
-/
module

public import Perennial.Proof.internal.strconv.ParseUintBasics
public import Perennial.Proof.internal.strconv.FormatBasics
public import Perennial.Spec.internal.strconv.ParseUint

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
abbrev internal.strconv.ParseUint.specAtBase0 : Prop :=
  ∀ (n : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (App (App (Val (@! ParseUint)) (Val #(internal.strconv.fmtUint n (W64 10)))) (Val #(W64 0))) (Val #(W64 64)))
    {{ RET (PairV #n #GoInterface.nil); True }}

end spec

end Perennial
