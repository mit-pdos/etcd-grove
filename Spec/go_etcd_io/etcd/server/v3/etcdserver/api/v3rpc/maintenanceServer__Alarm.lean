/- The inner Alarm call, for the AlarmList workload (GET, all members and all alarms). -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmEntry

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3


section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


/-- The decoded request of the AlarmList client. -/
def v3rpc.alarmListReq : AlarmReqC := ⟨W32 0, W64 0, W32 0, []⟩

def v3rpc.alarmListModel : apply.AlarmModel := ⟨W32 0, W32 0, W64 0⟩

/-- The applier's empty alarm response. The server fills its header in this RPC. -/
def v3rpc.alarmGetReply (resp : Loc) : IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗
    structFieldRef etcdserverpb.AlarmResponse go!"Header" resp ↦ (null : Loc) ∗
    (∃ sl : GoSlice, structFieldRef etcdserverpb.AlarmResponse go!"Alarms" resp ↦□ sl ∗
      sl ↦*□ ([] : List Loc)) ∗ pbMsg etcdserverpb.AlarmResponse resp [])

def v3rpc.alarmGetResult (P : IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(P ∗ (⌜err = GoInterface.nil⌝ -∗ v3rpc.alarmGetReply resp))

abbrev v3rpc.maintenanceServer.Alarm.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (ctx : GoInterfaceOk) (r : Loc)
    (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        alarmReqRoC r v3rpc.alarmListReq ∗ P ∗ A.revR ∗
        authRaftOk s ctx (irrAlarm v3rpc.alarmListModel) etcdserverpb.AlarmResponse.ty
          iprop(P ∗ A.revR) (v3rpc.alarmGetResult iprop(P ∗ A.revR)) }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Alarm"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        P ∗ A.revR ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ c : AlarmRespC, alarmRespRoC resp c ∗ ⌜c.alarms = []⌝) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)) }}

end spec
end EtcdGrove
end Perennial
