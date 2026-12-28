/-
`pbtext.AppendCompactString(out, s)` (golang/protobuf's quoting): `out`, owned with its capacity, with the quoted `s`
appended, at most four bytes for each of `s`'s; which bytes is not said.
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
abbrev AppendCompactString.spec : Prop :=
  ∀ (out : GoSlice) (bs : List w8) (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ out ↦* bs ∗ ownSliceCap w8 out (DFrac.own 1) }}
    (App (App (Val (@! models_lab.pbtext.AppendCompactString)) (Val #out)) (Val #s))
  {{ (out' : GoSlice) (bs' : List w8), RET #out'; out' ↦* bs' ∗ ownSliceCap w8 out' (DFrac.own 1) ∗
      ⌜bs'.length ≤ bs.length + (4 * s.length + 2)⌝ }}

end spec

end models_lab.pbtext
end Perennial
