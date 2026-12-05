/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelMergeFrom(src)` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`): a frozen `src` (or nil) merged into a
`ClusterMemberAttrSetRequest` being decoded (`clusterMemberAttrSetReqMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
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
abbrev ClusterMemberAttrSetRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : ClusterMemberAttrSetReqC) (src : Loc) (cs : ClusterMemberAttrSetReqC),
  {{ clusterMemberAttrSetReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ clusterMemberAttrSetReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); clusterMemberAttrSetReqDecSt l (if src = null then c else clusterMemberAttrSetReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
