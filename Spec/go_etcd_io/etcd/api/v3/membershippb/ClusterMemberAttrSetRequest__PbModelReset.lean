/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelReset()` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`; `proto.Reset`): `*m = ClusterMemberAttrSetRequest{}`, on an owned
message in any state. Lean-first.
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
abbrev ClusterMemberAttrSetRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ clusterMemberAttrSetReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val membershippb.ClusterMemberAttrSetRequest) }}

end spec

end EtcdGrove
end Perennial
