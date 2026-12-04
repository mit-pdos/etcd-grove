/-
`jsoncodec.seqLenBytes(b, i)`: `seqLen` on bytes, `seqLenAt bs i` (the length of the valid UTF-8
sequence at `b[i]`, or `1`). Proved in `Net/Proof/models_lab/jsoncodec/seqLenBytes.lean`.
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
abbrev seqLenBytes.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64), uint.nat i < bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.seqLenBytes)) (Val #b)) (Val #i))
  {{ RET #(W64 ((seqLenAt bs (uint.nat i) : Nat) : Int)); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
