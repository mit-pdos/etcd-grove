/- The Status receive model exposes the three fields used to choose a
leadership target. A missing header remains distinguishable from an ID of zero. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

instance StatusReqC.msgCountable : Pos.Countable StatusReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DowngradeInfoC.msgCountable : Pos.Countable DowngradeInfoC :=
  .ofInjective (fun r => Pos.Countable.encode (r.enabled, r.targetVersion, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance StatusRespC.msgCountable : Pos.Countable StatusRespC :=
  .ofInjective (fun r => Pos.Countable.encode
    (r.header, r.version, r.dbSize, r.leader, r.raftIndex, r.raftTerm, r.raftAppliedIndex,
     r.errors, r.dbSizeInUse, r.isLearner, r.storageVersion, r.dbSizeQuota, r.downgradeInfo, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section wire
variable [GooseExts] [GoGlobalContext]

abbrev statusReqWire : ProtoWire :=
  ⟨etcdserverpb.StatusRequest.ty, StatusReqC, statusReqTree, inferInstance⟩

abbrev statusRespWire : ProtoWire :=
  ⟨etcdserverpb.StatusResponse.ty, StatusRespC, statusRespTree, inferInstance⟩

end wire

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def pbStatusRequest : ProtoMsg GF where
  ty := etcdserverpb.StatusRequest.ty
  M := StatusReqC
  tree := statusReqTree
  send p m := iprop(∃ v : etcdserverpb.StatusRequest, p ↦ v ∗
    ⌜m = ⟨[]⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := statusReqSize
  recv := statusReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.StatusRequest))
  own p := iprop(∃ v : etcdserverpb.StatusRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbStatusRequestT : ProtoMsgT GF := { pbStatusRequest with }

@[simp] theorem pbStatusRequest_wire :
    (pbStatusRequest (GF := GF)).wire = statusReqWire := rfl

def statusMemberAt (p : Loc) (h : Option HdrC) : IProp GF :=
  match h with
  | none => iprop(⌜p = null⌝)
  | some v => iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦□ v.memberId)

instance statusMemberAt_persistent (p : Loc) (h : Option HdrC) :
    Persistent (statusMemberAt (GF := GF) p h) := by
  cases h <;> unfold statusMemberAt <;> infer_instance

def maintStatusRecv (p : Loc) (m : StatusRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ ph : Loc,
    p.[etcdserverpb.StatusResponse, go!"Header"] ↦□ ph ∗ statusMemberAt ph m.header ∗
    p.[etcdserverpb.StatusResponse, go!"Leader"] ↦□ m.leader ∗
    p.[etcdserverpb.StatusResponse, go!"IsLearner"] ↦□ m.isLearner)

instance maintStatusRecv_persistent (p : Loc) (m : StatusRespC) :
    Persistent (maintStatusRecv (GF := GF) p m) := by
  unfold maintStatusRecv
  infer_instance

def pbStatusResponse : ProtoMsg GF where
  ty := etcdserverpb.StatusResponse.ty
  M := StatusRespC
  tree := statusRespTree
  send := statusRespRoC
  recv := maintStatusRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.StatusResponse))
  own p := iprop(∃ v : etcdserverpb.StatusResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbStatusResponseT : ProtoMsgT GF := { pbStatusResponse with }

@[simp] theorem pbStatusResponse_wire :
    (pbStatusResponse (GF := GF)).wire = statusRespWire := rfl

end etcd_dist
end EtcdGrove
end Perennial
