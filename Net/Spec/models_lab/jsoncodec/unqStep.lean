/-
`jsoncodec.unqStep(out, b, j)` at any `j` in `b`: appends `(stepF bs j).1` to `out` and returns the
index `(stepF bs j).2`. Proved in `Net/Proof/models_lab/jsoncodec/unqStep.lean`.
-/
module

public import Net.Proof.models_lab.jsoncodec.Base
public import Net.Proof.models_lab.jsoncodec.Unquote

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace models_lab.jsoncodec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.jsoncodec.Assumptions]

/-- See the file header. -/
abbrev unqStep.spec : Prop :=
  ∀ (out : GoSlice) (os : List w8) (b : GoSlice) (dq : DFrac) (bs : List w8) (j : w64),
    uint.nat j < bs.length →
  {{ (out ↦* os ∗ ownSliceCap w8 out (DFrac.own 1) ∗ b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.jsoncodec.unqStep)) (Val #out)) (Val #b)) (Val #j))
  {{ (out' : GoSlice), RET (PairV #out' #(W64 (((stepF bs (uint.nat j)).2 : Nat) : Int)));
      out' ↦* (os ++ (stepF bs (uint.nat j)).1) ∗ ownSliceCap w8 out' (DFrac.own 1) ∗ b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
