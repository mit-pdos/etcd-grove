/- Heap models for the Maintenance unary RPCs. Each request send owns a
literal with no unknown fields. At the receiving member the decoded request
is frozen, so Alarm may be marshaled into a Raft entry. Reply sends freeze
the complete message. Clients read only the fields used by the workload. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RepEncM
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

/-- **An `AlarmList` reply as its client reads it**: the alarms sent, in order, each with its `MemberID` and `Alarm`. Nothing writes
these fields after the decoding, so they are read-only. `MemberID` (#102 item 16): `AlarmDisarm` reads it of an alarm listed. Evidence:
`examples/axiomcx/alarmmember` (`TestDecode`, 100 alarms of distinct ids over a real connection, read by several goroutines under
`-race`; `TestThreeAlarms`, `TestMemberID`, real clusters). -/
def maintAlarmRecv (p : Loc) (m : AlarmRespC) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc),
    p.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦□ sl ∗ sl ↦*□ ps ∗
    [∗list] a;q ∈ m.alarms;ps, q.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ a.memberID ∗
      q.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm)

instance maintAlarmRecv_persistent (p : Loc) (m : AlarmRespC) :
    Persistent (maintAlarmRecv (GF := GF) p m) := by
  unfold maintAlarmRecv
  infer_instance

def pbDefragmentRequest : ProtoMsg GF where
  ty := etcdserverpb.DefragmentRequest.ty
  M := DefragReqC
  tree := defragReqTree
  enc := some defragReqEncM
  send p m := iprop(defragReqOwnC p m ∗ ⌜m.uf = [] ∧ defragReqSize m < grpcMsgMax⌝)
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
  enc := some defragRepEncM
  send := defragRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.DefragmentResponse))
  own p := iprop(∃ v : etcdserverpb.DefragmentResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbDefragmentResponseT : ProtoMsgT GF := { pbDefragmentResponse with }

@[simp] theorem pbDefragmentResponse_wire :
    (pbDefragmentResponse (GF := GF)).wire = defragRespWire := rfl

def pbHashKVRequest : ProtoMsg GF where
  ty := etcdserverpb.HashKVRequest.ty
  M := HashKVReqC
  tree := hashKVReqTree
  enc := some hashKVReqEncM
  send p m := iprop(hashKVReqOwnC p m ∗ ⌜m.uf = [] ∧ hashKVReqSize m < grpcMsgMax⌝)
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
  enc := some hashKVRepEncM
  send := hashKVRespRoC
  recv := maintHashRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.HashKVResponse))
  own p := iprop(∃ v : etcdserverpb.HashKVResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbHashKVResponseT : ProtoMsgT GF := { pbHashKVResponse with }

@[simp] theorem pbHashKVResponse_wire :
    (pbHashKVResponse (GF := GF)).wire = hashKVRespWire := rfl

def pbAlarmRequest : ProtoMsg GF where
  ty := etcdserverpb.AlarmRequest.ty
  M := AlarmReqC
  tree := alarmReqTree
  enc := some alarmReqEncM
  send p m := iprop(alarmReqOwnC p m ∗ ⌜m.uf = [] ∧ alarmReqSize m < grpcMsgMax⌝)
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
  enc := some alarmRepEncM
  send := alarmRespRoC
  recv := maintAlarmRecv
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.AlarmResponse))
  own p := iprop(∃ v : etcdserverpb.AlarmResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbAlarmResponseT : ProtoMsgT GF := { pbAlarmResponse with }

@[simp] theorem pbAlarmResponse_wire :
    (pbAlarmResponse (GF := GF)).wire = alarmRespWire := rfl

/-- MoveLeader's request: the caller's literal `&pb.MoveLeaderRequest{TargetID: t}` (no unknown
fields). -/
def pbMoveLeaderRequest : ProtoMsg GF where
  ty := etcdserverpb.MoveLeaderRequest.ty
  M := MoveLeaderReqC
  tree := moveLeaderReqTree
  enc := some moveLeaderReqEncM
  send p m := iprop(moveLeaderReqOwnC p m ∗ ⌜m.uf = [] ∧ moveLeaderReqSize m < grpcMsgMax⌝)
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
  enc := some moveLeaderRepEncM
  send := moveLeaderRespRoC
  recv := fun p _ => iprop(⌜p ≠ null⌝)
  recv_persistent _ _ := inferInstance
  blank p := iprop(p ↦ (zero_val etcdserverpb.MoveLeaderResponse))
  own p := iprop(∃ v : etcdserverpb.MoveLeaderResponse, p ↦ v)
  blank_own p := by iintro H; iexists _; iexact H

def pbMoveLeaderResponseT : ProtoMsgT GF := { pbMoveLeaderResponse with }

@[simp] theorem pbMoveLeaderResponse_wire :
    (pbMoveLeaderResponse (GF := GF)).wire = moveLeaderRespWire := rfl

end etcd_dist
end EtcdGrove
end Perennial
