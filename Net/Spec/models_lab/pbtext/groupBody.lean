/-
`pbtext.groupBody(num, b)` of a group's value `b`, its fields `body` and its end tag `etag` (of field `num`,
a varint protobuf-go accepts, so perhaps not minimal): the fields, and a way back.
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
abbrev groupBody.spec : Prop :=
  ∀ (num : w64) (b : GoSlice) (dq : DFrac) (body etag : List w8),
  EtcdGrove.TagOk false (uint.nat num) 4 etag →
  {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ b ↦*{dq} (body ++ etag) }}
    (App (App (Val (@! models_lab.pbtext.groupBody)) (Val #num)) (Val #b))
  {{ (s : GoSlice), RET #s; s ↦*{dq} body ∗ (s ↦*{dq} body -∗ b ↦*{dq} (body ++ etag)) }}

end spec

end models_lab.pbtext
end Perennial
