/-
`pbtext.NewEncoder()`: a fresh encoder, owned.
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
abbrev NewEncoder.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext }}
    (App (Val (@! models_lab.pbtext.NewEncoder)) (Val #()))
  {{ (e : Loc), RET #e; ownEncoderN e 0 }}

end spec

end models_lab.pbtext
end Perennial
