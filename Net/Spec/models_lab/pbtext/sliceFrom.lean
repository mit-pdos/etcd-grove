/-
`pbtext.sliceFrom(b, n)` is `b[n:]`, for an `n` within `b` (it panics on any other): the rest of `b`, and a way back.
-/
module

public import Net.Proof.models_lab.pbtext.Defs

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.pbtext

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbtext.Assumptions]

/-- See the file header. -/
abbrev sliceFrom.spec : Prop :=
  ∀ (b : GoSlice) (n : w64) (dq : DFrac) (bs : List w8), 0 ≤ sint.Z n → sint.Z n ≤ bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.pbtext.sliceFrom)) (Val #b)) (Val #n))
  {{ (s : GoSlice), RET #s; s ↦*{dq} bs.drop (sint.nat n) ∗
      (s ↦*{dq} bs.drop (sint.nat n) -∗ b ↦*{dq} bs) }}

end spec

end models_lab.pbtext
end Perennial
