/- The inner Alarm call, for any request whose proposal answers (a GET, an ACTIVATE of NOSPACE, a DEACTIVATE). -/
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


/-- The applier's response to `am`: its alarms (`alarmMemsOk` at a set `S` of which the caller knows `W S`), frozen, and no
header, which the server fills in this RPC. -/
def v3rpc.alarmReplyAt (am : apply.AlarmModel) (W : AlarmSet → IProp GF) (resp : Loc) : IProp GF :=
  iprop(⌜resp ≠ null⌝ ∗
    structFieldRef etcdserverpb.AlarmResponse go!"Header" resp ↦ (null : Loc) ∗
    (∃ (sl : GoSlice) (ps : List Loc) (ms : List AlarmMemC) (S : AlarmSet),
      structFieldRef etcdserverpb.AlarmResponse go!"Alarms" resp ↦□ sl ∗ sl ↦*□ ps ∗
      ([∗list] p;k ∈ ps;ms, alarmMemRoC p k) ∗ ⌜alarmMemsOk am S ms⌝ ∗ W S) ∗ pbMsg etcdserverpb.AlarmResponse resp [])

def v3rpc.alarmResult (am : apply.AlarmModel) (W : AlarmSet → IProp GF) (P : IProp GF) (resp : Loc) (err : GoInterface) :
    IProp GF :=
  iprop(P ∗ (⌜err = GoInterface.nil⌝ -∗ v3rpc.alarmReplyAt am W resp))

/-- **`ms.Alarm(ctx, r)`** (`v3rpc/maintenance.go`) of the decoded request `q`: `EtcdServer.Alarm` (its proposal the contract
`authRaftOk`, which says for which requests it answers: `apply.alarmActOk`'s), then the reply's header. On success the reply
holds **exactly** the members of `alarmMemsOk` at the alarm set `S` the request met, with the caller's `W S` (where `S` stands
in the log). On an error, nothing is said of the alarms. (#89 piece H, 2026-12-24: until then the `GET` of every alarm only, and
of its reply only that its alarms are all `NOSPACE`.) -/
abbrev v3rpc.maintenanceServer.Alarm.spec : Prop :=
  ∀ (ms s : Loc) (A : v3rpc.KVAns GF) (cid mid : w64) (ctx : GoInterfaceOk) (r : Loc)
    (q : AlarmReqC) (W : AlarmSet → IProp GF) (P : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        structFieldRef v3rpc.maintenanceServer go!"a" ms ↦□
          (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
        v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s A cid mid ∗
        alarmReqRoC r q ∗ ⌜alarmReqSize q < reqSizeMax⌝ ∗ P ∗ A.revR ∗
        authRaftOk s ctx (irrAlarm (alarmModelOf q)) etcdserverpb.AlarmResponse.ty
          iprop(P ∗ A.revR) (v3rpc.alarmResult (alarmModelOf q) W iprop(P ∗ A.revR)) }}
      (App (App (Val (ms @!! go.GoType.PointerType v3rpc.maintenanceServer.ty @!! go!"Alarm"))
        (Val #(GoInterface.ok ctx))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        P ∗ A.revR ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (c : AlarmRespC) (S : AlarmSet), alarmRespRoC resp c ∗
            ⌜alarmMemsOk (alarmModelOf q) S c.alarms⌝ ∗ W S) ∨
         (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err)) }}

end spec
end EtcdGrove
end Perennial
