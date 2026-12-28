/-
`pbtext.hexDigit(d)`: some byte (the digit; the text is not specified).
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
abbrev hexDigit.spec : Prop :=
  ∀ (d : w8),
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.pbtext.hexDigit)) (Val #d))
  {{ (c : w8), RET #c; True }}

end spec

end models_lab.pbtext
end Perennial
