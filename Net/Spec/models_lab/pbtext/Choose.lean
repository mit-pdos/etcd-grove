/-
`pbtext.Choose()`: some boolean.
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
abbrev Choose.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! models_lab.pbtext.Choose)) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end models_lab.pbtext
end Perennial
