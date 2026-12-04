/-
`jsoncodec.unquote(b, i)` at any `i` in `b` (the opening quote where `Str` calls it): the decoded
contents `unqFrom bs (i+1)` and the index after the closing quote, `unqEnd bs (i+1) + 1`, for every
input. Proved in `Net/Proof/models_lab/jsoncodec/unquote.lean`.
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
abbrev unquote.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64), uint.nat i < bs.length →
  {{ (b ↦*{dq} bs : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.unquote)) (Val #b)) (Val #i))
  {{ RET (PairV #(unqFrom bs (uint.nat i + 1))
        #(W64 ((unqEnd bs (uint.nat i + 1) + 1 : Nat) : Int))); b ↦*{dq} bs }}

end spec

end models_lab.jsoncodec
end Perennial
