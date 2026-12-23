/- Heap models for the Maintenance unary RPCs. Each request send owns a
literal with no unknown fields. At the receiving member the decoded request
is frozen, so Alarm may be marshaled into a Raft entry. Reply sends freeze
the complete message. Clients read only the fields used by the workload. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def maintHashRecv (p : Loc) (m : HashKVRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ p.[etcdserverpb.HashKVResponse, go!"HashRevision"] ↦□ m.hashRevision ∗
    p.[etcdserverpb.HashKVResponse, go!"CompactRevision"] ↦□ m.compactRevision ∗
    p.[etcdserverpb.HashKVResponse, go!"Hash"] ↦□ m.hash)

instance maintHashRecv_persistent (p : Loc) (m : HashKVRespC) :
    Persistent (maintHashRecv (GF := GF) p m) := by
  unfold maintHashRecv
  infer_instance

def maintAlarmRecv (p : Loc) (m : AlarmRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc),
    p.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦□ sl ∗ sl ↦*□ ps ∗
    [∗list] a;q ∈ m.alarms;ps, q.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm)

instance maintAlarmRecv_persistent (p : Loc) (m : AlarmRespC) :
    Persistent (maintAlarmRecv (GF := GF) p m) := by
  unfold maintAlarmRecv
  infer_instance

def pbDefragmentRequest : ProtoMsg GF where
  ty := etcdserverpb.DefragmentRequest.ty
  M := DefragReqC
  tree := defragReqTree
  send p m := iprop(∃ v : etcdserverpb.DefragmentRequest, p ↦ v ∗
    ⌜m = ⟨[]⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := defragReqSize
  recv := defragReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DefragmentRequest))
  own p := iprop(∃ v : etcdserverpb.DefragmentRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDefragmentRequestT : ProtoMsgT GF := { pbDefragmentRequest with }

@[simp] theorem pbDefragmentRequest_wire :
    (pbDefragmentRequest (GF := GF)).wire = defragReqWire := rfl

def pbDefragmentResponse : ProtoMsg GF where
  ty := etcdserverpb.DefragmentResponse.ty
  M := DefragRespC
  tree := defragRespTree
  send := defragRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DefragmentResponse))
  own p := iprop(∃ v : etcdserverpb.DefragmentResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbDefragmentResponse`: a type etcd's log interceptor does not read. -/
theorem pbDefragmentResponse_notKv : ¬ kvRespTy (pbDefragmentResponse (GF := GF)).ty := by
  simp [kvRespTy, pbDefragmentResponse, etcdserverpb.DefragmentResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

def pbDefragmentResponseT : ProtoMsgT GF := { pbDefragmentResponse with }

@[simp] theorem pbDefragmentResponse_wire :
    (pbDefragmentResponse (GF := GF)).wire = defragRespWire := rfl

def pbHashKVRequest : ProtoMsg GF where
  ty := etcdserverpb.HashKVRequest.ty
  M := HashKVReqC
  tree := hashKVReqTree
  send p m := iprop(∃ v : etcdserverpb.HashKVRequest, p ↦ v ∗
    ⌜m = ⟨v.Revision', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := hashKVReqSize
  recv := hashKVReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.HashKVRequest))
  own p := iprop(∃ v : etcdserverpb.HashKVRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbHashKVRequestT : ProtoMsgT GF := { pbHashKVRequest with }

@[simp] theorem pbHashKVRequest_wire :
    (pbHashKVRequest (GF := GF)).wire = hashKVReqWire := rfl

def pbHashKVResponse : ProtoMsg GF where
  ty := etcdserverpb.HashKVResponse.ty
  M := HashKVRespC
  tree := hashKVRespTree
  send := hashKVRespRoC
  recv := maintHashRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.HashKVResponse))
  own p := iprop(∃ v : etcdserverpb.HashKVResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbHashKVResponse`: a type etcd's log interceptor does not read. -/
theorem pbHashKVResponse_notKv : ¬ kvRespTy (pbHashKVResponse (GF := GF)).ty := by
  simp [kvRespTy, pbHashKVResponse, etcdserverpb.HashKVResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

def pbHashKVResponseT : ProtoMsgT GF := { pbHashKVResponse with }

@[simp] theorem pbHashKVResponse_wire :
    (pbHashKVResponse (GF := GF)).wire = hashKVRespWire := rfl

def pbAlarmRequest : ProtoMsg GF where
  ty := etcdserverpb.AlarmRequest.ty
  M := AlarmReqC
  tree := alarmReqTree
  send p m := iprop(∃ v : etcdserverpb.AlarmRequest, p ↦ v ∗
    ⌜m = ⟨v.Action', v.MemberID', v.Alarm', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := alarmReqSize
  recv p m := iprop(alarmReqRoC p m ∗ ⌜alarmReqSize m < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AlarmRequest))
  own p := iprop(∃ v : etcdserverpb.AlarmRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbAlarmRequestT : ProtoMsgT GF := { pbAlarmRequest with }

@[simp] theorem pbAlarmRequest_wire :
    (pbAlarmRequest (GF := GF)).wire = alarmReqWire := rfl

def pbAlarmResponse : ProtoMsg GF where
  ty := etcdserverpb.AlarmResponse.ty
  M := AlarmRespC
  tree := alarmRespTree
  send := alarmRespRoC
  recv := maintAlarmRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AlarmResponse))
  own p := iprop(∃ v : etcdserverpb.AlarmResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbAlarmResponse`: a type etcd's log interceptor does not read. -/
theorem pbAlarmResponse_notKv : ¬ kvRespTy (pbAlarmResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAlarmResponse, etcdserverpb.AlarmResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

def pbAlarmResponseT : ProtoMsgT GF := { pbAlarmResponse with }

@[simp] theorem pbAlarmResponse_wire :
    (pbAlarmResponse (GF := GF)).wire = alarmRespWire := rfl

/-- MoveLeader's request: the caller's literal `&pb.MoveLeaderRequest{TargetID: t}` (no unknown
fields). -/
def pbMoveLeaderRequest : ProtoMsg GF where
  ty := etcdserverpb.MoveLeaderRequest.ty
  M := MoveLeaderReqC
  tree := moveLeaderReqTree
  send p m := iprop(∃ v : etcdserverpb.MoveLeaderRequest, p ↦ v ∗
    ⌜m = ⟨v.TargetID', []⟩ ∧ v.unknownFields' = slice.nil⌝)
  wireLen := moveLeaderReqSize
  recv := moveLeaderReqRoC
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.MoveLeaderRequest))
  own p := iprop(∃ v : etcdserverpb.MoveLeaderRequest, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbMoveLeaderRequestT : ProtoMsgT GF := { pbMoveLeaderRequest with }

@[simp] theorem pbMoveLeaderRequest_wire :
    (pbMoveLeaderRequest (GF := GF)).wire = moveLeaderReqWire := rfl

/-- MoveLeader's response: the client reads none of its fields (as Defragment's). -/
def pbMoveLeaderResponse : ProtoMsg GF where
  ty := etcdserverpb.MoveLeaderResponse.ty
  M := MoveLeaderRespC
  tree := moveLeaderRespTree
  send := moveLeaderRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.MoveLeaderResponse))
  own p := iprop(∃ v : etcdserverpb.MoveLeaderResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

/-- `pbMoveLeaderResponse`: a type etcd's log interceptor does not read. -/
theorem pbMoveLeaderResponse_notKv : ¬ kvRespTy (pbMoveLeaderResponse (GF := GF)).ty := by
  simp [kvRespTy, pbMoveLeaderResponse, etcdserverpb.MoveLeaderResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

def pbMoveLeaderResponseT : ProtoMsgT GF := { pbMoveLeaderResponse with }

@[simp] theorem pbMoveLeaderResponse_wire :
    (pbMoveLeaderResponse (GF := GF)).wire = moveLeaderRespWire := rfl

end etcd_dist
end EtcdGrove
end Perennial
