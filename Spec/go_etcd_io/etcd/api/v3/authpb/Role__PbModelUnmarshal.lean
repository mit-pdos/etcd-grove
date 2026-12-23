/-
`(*authpb.Role).PbModelUnmarshal(b)` (#91 landing B2, by #37's S4.1 recipe; `proto.Unmarshal`): on an owned message in any
state, the reset and the decode at depth 10000; the decoded content (`authRoleDecodeC`), owned with its
permissions (`authRoleDecSt`: `auth.ownRoleX` is built from it), or a parse error, the message owned in some state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbRole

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
abbrev Role.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ authRoleAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType authpb.Role.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match authRoleDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          authRoleAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ authRoleDecSt l c }}

end spec

end EtcdGrove
end Perennial
