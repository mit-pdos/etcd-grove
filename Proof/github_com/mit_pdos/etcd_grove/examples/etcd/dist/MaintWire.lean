/- Auth-off Maintenance entries used by the distributed workload (#98).
The server and the client share these wire models. The caller must handle
every error, including a lost reply after a successful operation. -/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmEntry
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintMoveLeader
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintDowngrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReqEncM
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RepEncM

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net EtcdPb go_etcd_io.etcd.api.v3

-- gRPC queues store complete protobuf models, including unknown fields.
instance HdrC.msgCountable : Pos.Countable HdrC :=
  .ofInjective (fun r => Pos.Countable.encode (r.clusterId, r.memberId, r.revision, r.raftTerm, r.leaderId, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DefragReqC.msgCountable : Pos.Countable DefragReqC :=
  .ofInjective (fun r => Pos.Countable.encode r.uf)
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DefragRespC.msgCountable : Pos.Countable DefragRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance HashKVReqC.msgCountable : Pos.Countable HashKVReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.revision, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance HashKVRespC.msgCountable : Pos.Countable HashKVRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.hash, r.compactRevision, r.hashRevision, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AlarmReqC.msgCountable : Pos.Countable AlarmReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.action, r.memberID, r.alarm, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AlarmMemC.msgCountable : Pos.Countable AlarmMemC :=
  .ofInjective (fun r => Pos.Countable.encode (r.memberID, r.alarm, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance AlarmRespC.msgCountable : Pos.Countable AlarmRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.alarms, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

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

instance MoveLeaderReqC.msgCountable : Pos.Countable MoveLeaderReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.targetID, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance MoveLeaderRespC.msgCountable : Pos.Countable MoveLeaderRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section wire
variable [GooseExts] [GoGlobalContext]

abbrev defragReqWire : ProtoWire :=
  ⟨etcdserverpb.DefragmentRequest.ty, DefragReqC, defragReqTree, inferInstance, some defragReqEncM⟩

abbrev defragRespWire : ProtoWire :=
  ⟨etcdserverpb.DefragmentResponse.ty, DefragRespC, defragRespTree, inferInstance, some defragRepEncM⟩

abbrev hashKVReqWire : ProtoWire :=
  ⟨etcdserverpb.HashKVRequest.ty, HashKVReqC, hashKVReqTree, inferInstance, some hashKVReqEncM⟩

abbrev hashKVRespWire : ProtoWire :=
  ⟨etcdserverpb.HashKVResponse.ty, HashKVRespC, hashKVRespTree, inferInstance, some hashKVRepEncM⟩

abbrev alarmReqWire : ProtoWire :=
  ⟨etcdserverpb.AlarmRequest.ty, AlarmReqC, alarmReqTree, inferInstance, some alarmReqEncM⟩

abbrev alarmRespWire : ProtoWire :=
  ⟨etcdserverpb.AlarmResponse.ty, AlarmRespC, alarmRespTree, inferInstance, some alarmRepEncM⟩


abbrev statusReqWire : ProtoWire :=
  ⟨etcdserverpb.StatusRequest.ty, StatusReqC, statusReqTree, inferInstance, some statusReqEncM⟩

abbrev statusRespWire : ProtoWire :=
  ⟨etcdserverpb.StatusResponse.ty, StatusRespC, statusRespTree, inferInstance, some statusRepEncM⟩

abbrev moveLeaderReqWire : ProtoWire :=
  ⟨etcdserverpb.MoveLeaderRequest.ty, MoveLeaderReqC, moveLeaderReqTree, inferInstance, some moveLeaderReqEncM⟩

abbrev moveLeaderRespWire : ProtoWire :=
  ⟨etcdserverpb.MoveLeaderResponse.ty, MoveLeaderRespC, moveLeaderRespTree, inferInstance, some moveLeaderRepEncM⟩

end wire

variable {GF : BundledGFunctors}

/-- The cluster supplies a common H for every member and proves this law
once. Both the workload and the corruption checker compare answers with it. -/
def maintHashAgree (H : w64 → w64 → w32 → IProp GF) : IProp GF :=
  iprop(□ ∀ r c x y, H r c x -∗ H r c y -∗ ⌜x = y⌝)

instance maintHashAgree_persistent (H : w64 → w64 → w32 → IProp GF) :
    Persistent (maintHashAgree H) := by
  unfold maintHashAgree
  infer_instance

/-- Defragmentation leaves no reply field for the workload to check. -/
def etcdDefragSpecV (q : DefragReqC) (Φ : DefragRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = []⌝ ∗ ∀ a, Φ a)

/-- At any nonnegative requested revision, including zero, H describes the hash at
the two revisions in the reply. -/
def etcdHashKVSpecV (H : w64 → w64 → w32 → IProp GF)
    (q : HashKVReqC) (Φ : HashKVRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = [] ∧ 0 ≤ sint.Z q.revision⌝ ∗ ∀ a : HashKVRespC, H a.hashRevision a.compactRevision a.hash -∗ Φ a)

/-- **`Maintenance.Alarm`, tied to the cluster's log** (#89 piece H; the tie #102 item 16, 2026-12-24): any request the server is proved
for (`apply.alarmActOk`: a GET, an ACTIVATE of `NOSPACE`, a DEACTIVATE). A successful reply holds exactly the members
`apply.alarmReplyOf` gives at the alarm set of a prefix `L₀` of the cluster's log (`kvAlarms`), the one the request met: a GET those of
its type, an ACTIVATE its own pair, a DEACTIVATE its own pair if it was raised, else none. A DEACTIVATE takes the cluster's right to
disarm spent (`disarmSent`, persistent, so the call may be retried): whoever still holds the right knows that no log has one
(`disarmLogOk`). An error says nothing of whether the request took effect. -/
def etcdAlarmSpecT [GooseExts] [GooseInterp] [Gg : GooseGlobalGS HasLC.hasLC GF] (γ : KVNames) (q : AlarmReqC) (Φ : AlarmRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = [] ∧ apply.alarmActOk (alarmModelOf q)⌝ ∗ (⌜q.action ≠ alarmActDeactivate⌝ ∨ disarmSent γ) ∗
    ∀ (a : AlarmRespC) (L₀ : List EntryModel), monoListLbOwn γ.rlog L₀ -∗
      ⌜alarmMemsOk (alarmModelOf q) (kvAlarms γ.c0 L₀) a.alarms⌝ -∗ Φ a)

/-- The contract is about the cluster: a member's names serve it. -/
theorem etcdAlarmSpecT_same [GooseExts] [GooseInterp] [Gg : GooseGlobalGS HasLC.hasLC GF] {γ γ' : KVNames} (h : kvSame γ γ') :
    etcdAlarmSpecT (GF := GF) γ = etcdAlarmSpecT γ' := by
  obtain ⟨-, h2, -, -, h5, -, h7⟩ := h
  funext q Φ
  unfold etcdAlarmSpecT disarmSent
  rw [h2, h5, h7]

/-- The same adapter as `leaseSpecMd`, kept below the combined service table. -/
abbrev maintSpecMd {Q R : Type} (S : Q → (R → IProp GF) → IProp GF) :
    GrpcMd → Q → (R → IProp GF) → (GoString → IProp GF) → IProp GF :=
  fun _ m Φ Ψ => iprop(S m Φ ∗ □ ∀ d, Ψ d)

instance DowngradeReqC.msgCountable : Pos.Countable DowngradeReqC :=
  .ofInjective (fun r => Pos.Countable.encode (r.action, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

instance DowngradeRespC.msgCountable : Pos.Countable DowngradeRespC :=
  .ofInjective (fun r => Pos.Countable.encode (r.header, r.version, r.uf))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

section wire
variable [GooseExts] [GoGlobalContext]

abbrev downgradeReqWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeRequest.ty, DowngradeReqC, downgradeReqTree, inferInstance, some downgradeReqEncM⟩

abbrev downgradeRespWire : ProtoWire :=
  ⟨etcdserverpb.DowngradeResponse.ty, DowngradeRespC, downgradeRespTree, inferInstance, some downgradeRepEncM⟩

end wire

end etcd_dist

namespace etcd_dist_client

open Iris Iris.BI Net EtcdPb go_etcd_io.etcd.api.v3

variable {GF : BundledGFunctors}

/-- **Status's client contract at the fact `P` of the answer**: an empty request, and `P` of the
decoded answer for the caller. (d4-status-srv, 2026-12-21: moved here, statement unchanged, from
`Spec/.../dist/client/MaintStatus.lean`, so that the Maintenance table below can name it.) -/
def etcdStatusSpecV (P : StatusRespC → IProp GF) (q : StatusReqC) (Φ : StatusRespC → IProp GF) : IProp GF :=
  iprop(⌜q.uf = []⌝ ∗ ∀ a, P a -∗ Φ a)

end etcd_dist_client

namespace etcd_dist

open Iris Iris.BI Net EtcdPb go_etcd_io.etcd.api.v3

variable {GF : BundledGFunctors}

/-- The six unary entries with auth off. All allow refusal. `Status` (d4-status-srv, #101 items 4
and 10) at the fact that no downgrade is enabled (#102 item 10). -/
def etcdMaintSvc [GooseExts] [GooseInterp] [GoGlobalContext] [Gg : GooseGlobalGS HasLC.hasLC GF] (γ : KVNames) (H : w64 → w64 → w32 → IProp GF) : GrpcSvc GF :=
  fun name =>
    if name = go!"/etcdserverpb.Maintenance/Defragment" then
      some (.unary ⟨defragReqWire, defragRespWire, maintSpecMd etcdDefragSpecV, false⟩)
    else if name = go!"/etcdserverpb.Maintenance/HashKV" then
      some (.unary ⟨hashKVReqWire, hashKVRespWire, maintSpecMd (etcdHashKVSpecV H), false⟩)
    else if name = go!"/etcdserverpb.Maintenance/Alarm" then
      some (.unary ⟨alarmReqWire, alarmRespWire, maintSpecMd (etcdAlarmSpecT γ), false⟩)
    else if name = go!"/etcdserverpb.Maintenance/Status" then
      some (.unary ⟨statusReqWire, statusRespWire,
        maintSpecMd (etcd_dist_client.etcdStatusSpecV (fun a => iprop(⌜statusNoDowngrade a⌝))), false⟩)
    else if name = go!"/etcdserverpb.Maintenance/MoveLeader" then
      some (.unary ⟨moveLeaderReqWire, moveLeaderRespWire, maintSpecMd etcdMoveLeaderSpecV, false⟩)
    else if name = go!"/etcdserverpb.Maintenance/Downgrade" then
      some (.unary ⟨downgradeReqWire, downgradeRespWire, maintSpecMd etcdDowngradeSpecV, false⟩)
    else none

end etcd_dist
end EtcdGrove
end Perennial
