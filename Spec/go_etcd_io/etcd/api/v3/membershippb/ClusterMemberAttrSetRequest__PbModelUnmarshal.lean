/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelUnmarshal(b)` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`; `proto.Unmarshal`): on an owned message in any
state, the reset and the decode at depth 10000; the decoded content (`clusterMemberAttrSetReqDecodeC`), owned with its
sub-messages frozen (`clusterMemberAttrSetReqOwnC`), or a parse error, the message owned in some state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequest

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
abbrev ClusterMemberAttrSetRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ clusterMemberAttrSetReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match clusterMemberAttrSetReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          clusterMemberAttrSetReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ clusterMemberAttrSetReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
