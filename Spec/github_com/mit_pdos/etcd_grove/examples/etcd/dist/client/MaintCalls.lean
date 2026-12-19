/- What the workload consumes from the three client methods. The method
receiver is the Maintenance object installed in a singleton client.
Timeouts and other failures give no facts about the response. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintWire

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net client go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

def maintClient (R : Loc → GoString → IProp GF) (cl : Loc) (ep : GoString) : IProp GF :=
  iprop(∃ mp : Loc, clientF cl go!"Maintenance" ↦□
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp :
      GoInterface) ∗ R mp ep)

instance maintClient_persistent (R : Loc → GoString → IProp GF)
    [∀ m ep, Persistent (R m ep)] (cl : Loc) (ep : GoString) :
    Persistent (maintClient R cl ep) := by
  unfold maintClient
  infer_instance

abbrev defragmentCall (R : Loc → GoString → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"Defragment")) (Val #(GoInterface.ok ci))) (Val #ep))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 }}

abbrev hashKVCall (R : Loc → GoString → IProp GF) (H : w64 → w64 → w32 → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (rev : w64),
  0 ≤ sint.Z rev →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"HashKV")) (Val #(GoInterface.ok ci))) (Val #ep)) (Val #rev))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (r c : w64) (x : w32),
        resp.[go_etcd_io.etcd.client.v3.HashKVResponse, go!"HashRevision"] ↦□ r ∗
        resp.[go_etcd_io.etcd.client.v3.HashKVResponse, go!"CompactRevision"] ↦□ c ∗
        resp.[go_etcd_io.etcd.client.v3.HashKVResponse, go!"Hash"] ↦□ x ∗ H r c x) ∨
       ⌜err ≠ GoInterface.nil⌝) }}

def safeAlarm (p : Loc) : IProp GF :=
  iprop(∃ a : w32, p.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a ∗ ⌜a ≠ W32 2⌝)

instance safeAlarm_persistent (p : Loc) : Persistent (safeAlarm (GF := GF) p) := by
  unfold safeAlarm
  infer_instance

abbrev alarmListCall (R : Loc → GoString → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"AlarmList")) (Val #(GoInterface.ok ci)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (sl : GoSlice) (ps : List Loc),
        resp.[go_etcd_io.etcd.client.v3.AlarmResponse, go!"Alarms"] ↦□ sl ∗
        sl ↦*□ ps ∗ ([∗list] p ∈ ps, safeAlarm p)) ∨ ⌜err ≠ GoInterface.nil⌝) }}

end Perennial.EtcdGrove.etcd_dist_client
