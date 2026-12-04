/-
`jsoncodec.appendRune(out, r)`: appends `encR r` (the UTF-8 encoding of the code point `r`, for
`r` below `0x110000` and not a surrogate: `utf8.AppendRune`). Proved in
`Net/Proof/models_lab/jsoncodec/appendRune.lean`.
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
abbrev appendRune.spec : Prop :=
  ∀ (out : GoSlice) (os : List w8) (r : w64),
  {{ (out ↦* os ∗ ownSliceCap w8 out (DFrac.own 1) : IProp GF) }}
    (App (App (Val (@! models_lab.jsoncodec.appendRune)) (Val #out)) (Val #r))
  {{ (out' : GoSlice), RET #out'; out' ↦* (os ++ encR r) ∗ ownSliceCap w8 out' (DFrac.own 1) }}

end spec

end models_lab.jsoncodec
end Perennial
