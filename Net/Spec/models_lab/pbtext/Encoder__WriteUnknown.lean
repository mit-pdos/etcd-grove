/-
`(*pbtext.Encoder).WriteUnknown(b)` of unknown fields as protobuf-go's decoder keeps them (`WFields`: whole
fields, groups closed; `EtcdGrove.ufWire` gives it, `TextWire.wfields_of_ufWire`): written, `b` only read. On other bytes it panics.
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
abbrev Encoder.WriteUnknown.spec : Prop :=
  ∀ (e : Loc) (n : Nat) (b : GoSlice) (dq : DFrac) (bs : List w8), EtcdGrove.WFields 10001 bs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.models_lab.pbtext ∗ ownEncoderN e n ∗ b ↦*{dq} bs }}
    (App (Val (e @!! go.GoType.PointerType models_lab.pbtext.Encoder.ty @!! go!"WriteUnknown")) (Val #b))
  {{ RET #(); ownEncoderN e (n + 64 * bs.length) ∗ b ↦*{dq} bs }}

end spec

end models_lab.pbtext
end Perennial
