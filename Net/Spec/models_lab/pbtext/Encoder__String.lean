/-
`(*pbtext.Encoder).String()`: some string (what the encoder wrote), the encoder given back.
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
abbrev Encoder.String.spec : Prop :=
  ∀ (e : Loc) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoderN e n }}
    (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; ⌜s.length ≤ n⌝ ∗ ownEncoderN e n }}

end spec

end models_lab.pbtext
end Perennial
