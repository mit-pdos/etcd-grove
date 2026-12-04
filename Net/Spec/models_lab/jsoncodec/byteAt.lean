/-
`jsoncodec.byteAt(b, k)`: `b[k]`, or `0` past the end of `b` (`bs.getD k 0`), for any `k`. Proved in
`Net/Proof/models_lab/jsoncodec/byteAt.lean`.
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
abbrev byteAt.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (k : w64),
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.byteAt)) (Val #b)) (Val #k))
  {{ RET #(bs.getD (uint.nat k) (W8 0)); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
