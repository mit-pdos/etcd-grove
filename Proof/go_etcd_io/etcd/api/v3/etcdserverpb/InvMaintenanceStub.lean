/- The generated Maintenance client stores a gRPC connection. Errors
carry no facts about the state of the operation at the member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ReplySize

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb etcd_dist
open go_etcd_io.etcd.cache.v3 (statusErrOk)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def maintenanceStubAt (mc conn : Loc) : IProp GF :=
  iprop(structFieldRef etcdserverpb.maintenanceClient go!"cc" mc ↦□
    (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ClientConn.ty) #conn :
      GoInterface))

instance maintenanceStubAt_persistent (mc conn : Loc) :
    Persistent (maintenanceStubAt (GF := GF) mc conn) := by
  unfold maintenanceStubAt
  infer_instance

def defragmentCallOut (Q : DefragRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DefragRespC, ⌜resp ≠ null⌝ ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

def hashKVCallOut (Q : HashKVRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : HashKVRespC, maintHashRecv resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- MoveLeader's reply carries nothing the caller reads (as Defragment's). -/
def moveLeaderCallOut (Q : MoveLeaderRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : MoveLeaderRespC, ⌜resp ≠ null⌝ ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- Downgrade's reply carries the cluster version at the member, which the caller can read. -/
def downgradeCallOut (Q : DowngradeRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DowngradeRespC, downgradeRespRd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

/-- **The downgrade actions the client knows**, `clientv3.DowngradeValidate`, `DowngradeEnable` and
`DowngradeCancel`: the protobuf enum's `VALIDATE` (0), `ENABLE` (1) and `CANCEL` (2), so that a known
action goes on the wire unchanged. -/
def downgradeActionOk (action : w32) : Prop :=
  action = W32 0 ∨ action = W32 1 ∨ action = W32 2

instance (action : w32) : Decidable (downgradeActionOk action) := by
  unfold downgradeActionOk; infer_instance

/-- A Downgrade request with a version within `strsSizeOk` is below gRPC's bound. -/
theorem downgradeReq_wireLen_lt (action : w32) (version : GoString) (h : strsSizeOk [version]) :
    (pbDowngradeRequest (GF := GF)).wireLen ⟨action, version, []⟩ < grpcMsgMax := by
  change downgradeReqSize ⟨action, version, []⟩ < grpcMsgMax
  have h1 := varSize_le (W64 (sint.Z action))
  have h2 := EtcdPb.lenSize_le version
  have h3 := strsSizeOk.lt_1 h
  have hl : version.length ≤ 2 ^ 30 := by simpa [strsSizeOk] using h
  have h4 : varintSize version.length ≤ 10 :=
    varintSize_le_of_lt128 9 _ (Nat.lt_of_le_of_lt hl (by decide))
  have h5 : 22 ≤ wireSlack := by decide
  simp only [downgradeReqSize, List.length_nil]
  omega

def alarmCallOut (Q : AlarmRespC → IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : AlarmRespC, maintAlarmRecv resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err))

end EtcdGrove
end Perennial
