/-
**The quota workload's `Maintenance` calls** (#89, #102 item 16). Lean-first (no Rocq counterpart).

- `alarmListCallT`, `alarmDisarmCall`: `(*Client).AlarmList`, `AlarmDisarm`, at any endpoints, over the view's contract
  tied to the cluster's log (`etcdAlarmSpecT`).
Its puts and transactions are `kv.Put.specO`'s and `txn.Commit.specO`'s (`spaceOffAt`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DisarmRight
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove

namespace etcd_dist_client

open Iris Iris.BI Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section alarm
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A client's `Maintenance` `mp` over the endpoints `eps`** of the cluster `γ` (persistent). -/
def alarmReceiver (γ : KVNames) (mp : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ conn : Loc, maintenanceRemoteAt mp conn ∗ isEtcdConn conn eps ∗
    isGrpcRpcsMd (Req := pbAlarmRequest) (Rep := pbAlarmResponse) eps go!"/etcdserverpb.Maintenance/Alarm"
      (maintSpecMd (etcdAlarmSpecT γ)))

instance alarmReceiver_persistent (γ : KVNames) (mp : Loc) (eps : List GoString) :
    Persistent (alarmReceiver (GF := GF) γ mp eps) := by
  unfold alarmReceiver; infer_instance

/-- A listed alarm `m` at `p` (persistent). -/
def alarmMemberAt (p : Loc) (m : AlarmMemC) : IProp GF :=
  iprop(p.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ m.memberID ∗
    p.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ m.alarm)

instance alarmMemberAt_persistent (p : Loc) (m : AlarmMemC) : Persistent (alarmMemberAt (GF := GF) p m) := by
  unfold alarmMemberAt; infer_instance

/-- **`AlarmList(ctx)`**: on success the alarms listed, all `NOSPACE` (no other is ever raised here); if there is one, it was
on at a log of the cluster (`alarmListed`). An error says nothing. -/
abbrev alarmListCallT (γ : KVNames) : Prop :=
  ∀ (mp : Loc) (eps : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      alarmReceiver γ mp eps ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"AlarmList")) (Val #(GoInterface.ok ci)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc) (ms : List AlarmMemC),
        resp.[go_etcd_io.etcd.client.v3.AlarmResponse, go!"Alarms"] ↦□ sl ∗
        sl ↦*□ ps ∗ ([∗list] m;p ∈ ms;ps, alarmMemberAt p m) ∗
        ⌜∀ m ∈ ms, m.alarm = alarmTyNoSpace⌝ ∗ (⌜ms ≠ []⌝ → ∃ r : Nat, alarmListed γ r)) ∨ ⌜err ≠ GoInterface.nil⌝) }}

/-- **`AlarmDisarm(ctx, am)`** of a listed `NOSPACE` alarm, the right to disarm spent. Nothing is said of the result:
whether the alarm is off, or on again, no caller learns. (`am` the zero member, which disarms every listed alarm, is out
of scope.) -/
abbrev alarmDisarmCall (γ : KVNames) : Prop :=
  ∀ (mp am : Loc) (m : AlarmMemC) (eps : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  m.alarm = alarmTyNoSpace →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      alarmReceiver γ mp eps ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ alarmMemberAt am m ∗ disarmSent γ }}
    (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"AlarmDisarm")) (Val #(GoInterface.ok ci))) (Val #am))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 }}

end alarm

end etcd_dist_client

end EtcdGrove
end Perennial
