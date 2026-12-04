/-
`jsoncodec.unqEsc(out, b, j)` at any `j` in `b` (a backslash where the decoder calls it): appends
`(escF bs j).1` to `out` and returns the index `(escF bs j).2`. Proved in
`Net/Proof/models_lab/jsoncodec/unqEsc.lean`.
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
abbrev unqEsc.spec : Prop :=
  ∀ (out : GoSlice) (os : List w8) (b : GoSlice) (dq : DFrac) (bs : List w8) (j : w64),
    uint.nat j < bs.length →
  {{ (out ↦* os ∗ ownSliceCap w8 out (DFrac.own 1) ∗ b ↦*{dq} bs : IProp GF) }}
    (App (App (App (Val (@! models_lab.jsoncodec.unqEsc)) (Val #out)) (Val #b)) (Val #j))
  {{ (out' : GoSlice), RET (PairV #out' #(W64 (((escF bs (uint.nat j)).2 : Nat) : Int)));
      out' ↦* (os ++ (escF bs (uint.nat j)).1) ∗ ownSliceCap w8 out' (DFrac.own 1) ∗ b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
