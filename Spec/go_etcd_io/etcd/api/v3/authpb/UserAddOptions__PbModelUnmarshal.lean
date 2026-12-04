/-
`(*authpb.UserAddOptions).PbModelUnmarshal(b)` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`userAddOptsAny`), resets it (`*m = UserAddOptions{}`) and decodes `b` into it: the decoded content
(`userAddOptsDecodeC bs`), owned (`userAddOptsOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev UserAddOptions.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ userAddOptsAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType authpb.UserAddOptions.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match userAddOptsDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          userAddOptsAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ userAddOptsOwnC l c }}

end spec

end EtcdGrove
end Perennial
