/-
`(*membershippb.ClusterMemberAttrSetRequest).PbModelAppend(b, cached)` (#37 IRR step 1, as `AuthRoleGrantPermissionRequest`): appends `clusterMemberAttrSetReqEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + clusterMemberAttrSetReqSize c < 2^48`), and the message must
marshal (its present sub-message's strings valid UTF-8, `clusterMemberAttrSetReqStrOk`: else the sub-message's
`PbModelAppend` returns an error). Lean-first.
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
abbrev ClusterMemberAttrSetRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (po : Loc) (us : GoSlice) (c : ClusterMemberAttrSetReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → clusterMemberAttrSetReqStrOk c → bs.length + clusterMemberAttrSetReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[membershippb.ClusterMemberAttrSetRequest, go!"Member_ID"] ↦{dq} c.memberID ∗
      l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦{dq} po ∗
      optAttributes po c.memberAttributes ∗ (if cached then clusterMemberAttrSetReqSubFresh po c else True) ∗
      l.[membershippb.ClusterMemberAttrSetRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType membershippb.ClusterMemberAttrSetRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[membershippb.ClusterMemberAttrSetRequest, go!"Member_ID"] ↦{dq} c.memberID ∗
      l.[membershippb.ClusterMemberAttrSetRequest, go!"MemberAttributes"] ↦{dq} po ∗
      l.[membershippb.ClusterMemberAttrSetRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ clusterMemberAttrSetReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
