/- Cluster responses use frozen member submessages. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberVals
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

/-- The protobuf content of a cluster member. A struct literal has no unknown fields. -/
def v3rpc.protoMember (mm : apply.MemberM) : MemberC :=
  ⟨mm.id, mm.name, mm.peerURLs, mm.clientURLs, mm.isLearner, []⟩

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The result of `membersToProtoMembers`, ready to go in a Cluster response. -/
def v3rpc.protoMembersAt (sl : GoSlice) (vs : List apply.MemberM) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦* ps ∗ ([∗list] p;k ∈ ps;vs.map v3rpc.protoMember, memberRoC p k))

/-- The `MemberList` response literal, given the converter's result and a frozen header,
owns the exact response content required by the protobuf codec. -/
theorem v3rpc.memberListResp_of_protoMembers (r : Loc) (v : etcdserverpb.MemberListResponse)
    (h : HdrC) (vs : List apply.MemberM) (hu : v.unknownFields' = slice.nil) :
    r ↦ v ∗ optHdr v.Header' (some h) ∗ v3rpc.protoMembersAt v.Members' vs ⊢
      memberListRespOwnC (GF := GF) r ⟨some h, vs.map v3rpc.protoMember, []⟩ := by
  unfold v3rpc.protoMembersAt
  iintro ⟨Hr, Hh, %ps, Hsl, Hms⟩
  iapply memberListRespOwnC_intro r v (some h) ps _ (DFrac.own 1) (DFrac.own 1) [] (ufWire_nil _)
  iframe Hr Hh Hsl Hms
  rw [hu]
  iapply ownSlice_nil

end defs

end EtcdGrove
end Perennial
