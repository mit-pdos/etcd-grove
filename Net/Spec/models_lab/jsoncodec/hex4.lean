/-
`jsoncodec.hex4(b, k)`: the value of the four hexadecimal digits at `b[k:k+4]` and whether they
are four hexadecimal digits in `b` (`hex4N`, `hex4Ok`), for any `k` below `2^63`. Proved in
`Net/Proof/models_lab/jsoncodec/hex4.lean`.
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
abbrev hex4.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (k : w64), uint.nat k < 2 ^ 63 →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.hex4)) (Val #b)) (Val #k))
  {{ RET (PairV #(W64 ((hex4N bs (uint.nat k) : Nat) : Int)) #(hex4Ok bs (uint.nat k)));
      b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
