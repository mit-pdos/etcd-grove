/- I-B. AlarmStore.restore with a linear observation at the locked writer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__restore
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- I-B. Create the alarm bucket at the client’s rest predicate, then observe the synced writer. -/
abbrev v3alarm.AlarmStore.restore.specObs : Prop :=
  ∀ (a abl lg be : Loc) (dq : DFrac) (γB : backend.BNames) (P : backend.BParams) (W Pk : IProp GF)
    (qo : Qp) (S : GoString → Prop) (r : GMap GoString backend.BktData) (tm : GoMap) (Sb : AlarmSet)
    (Pr : GMap GoString backend.BktData → IProp GF) (Q : IProp GF),
  S go!"alarm" → P.RB go!"alarm" = true → P.has mvcc.alarmBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      alarmBeAddr a ↦{dq} alarmBkIface abl ∗
      alarmBkBeAddr abl ↦□ (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be :
          GoInterface) ∗
      alarmBkLgAddr abl ↦□ lg ∗ ⌜lg ≠ null⌝ ∗ ⌜abl ≠ null⌝ ∗
      alarmTypesAddr a ↦ tm ∗ alarmMapAt (DFrac.own 1) tm [] ∗
      backend.isBackend γB P W Pk be Pr ∗ backend.bOpen γB qo ∗ backend.wbTok γB ∗ backend.wbTok γB ∗
      backend.bkRPool γB P be ∗ threadTok ∗
      backend.rbPart γB S r ∗ ⌜(r.lookup go!"alarm").getD ∅ = alarmBk Sb ∧ Sb.Nodup⌝ ∗
      backend.rbClaimToks γB P (· = go!"alarm") ∗
      backend.rbUpdS Pr S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) ∗
      backend.alarmSyncObs γB P W Pk Pr be qo S (r.insert go!"alarm" (alarmBk Sb)) Q }}
    (App (Val (a @!! go.GoType.PointerType v3alarm.AlarmStore.ty @!! go!"restore")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗
      alarmBeAddr a ↦{dq} alarmBkIface abl ∗ alarmTypesAddr a ↦ tm ∗ alarmMapAt (DFrac.own 1) tm Sb ∗
      backend.bOpen γB qo ∗ backend.bkRPool γB P be ∗ threadTok ∗
      backend.rbOwnIn γB S (r.insert go!"alarm" (alarmBk Sb)) ∗ Q ∗ backend.rbClaimToks γB P (· = go!"alarm") }}

end spec

end EtcdGrove
end Perennial
