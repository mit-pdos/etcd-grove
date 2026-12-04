/-
`jsoncodec.hexVal(c)`: the value of the hexadecimal digit `c` (`hexN`, `0` if it is not one).
Proved in `Net/Proof/models_lab/jsoncodec/hexVal.lean`.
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
abbrev hexVal.spec : Prop :=
  ∀ (c : w8),
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.jsoncodec.hexVal)) (Val #c))
  {{ RET #(W64 ((hexN c : Nat) : Int)); True }}

end spec

end models_lab.jsoncodec
end Perennial
