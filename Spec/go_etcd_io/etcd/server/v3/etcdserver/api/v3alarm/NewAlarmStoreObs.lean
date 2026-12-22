/- I-B. NewAlarmStore with a linear observation at the locked writer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStore
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B. Create the alarm bucket at the client’s rest predicate, then observe the synced writer. -/
abbrev v3alarm.NewAlarmStore.specObs : Prop :=
  ∀ (lg : Loc) (ab : GoInterface) (abl : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (Sb : AlarmSet)
    (Pr : GMap GoString backend.BktData → IProp GF) (Q : IProp GF)
    (PA : AlarmSet → Prop),
  S go!"alarm" → d.P.has mvcc.alarmBI → PA Sb →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm ∗
      ⌜lg ≠ null⌝ ∗
      ⌜ab = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.alarmBackend.ty) #abl⌝ ∗
      ⌜abl ≠ null⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"be" abl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.alarmBackend go!"lg" abl ↦□ lg ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbPart d.γB S r ∗ ⌜(r.lookup go!"alarm").getD ∅ = alarmBk Sb ∧ Sb.Nodup⌝ ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      backend.rbUpdS Pr S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) ∗
      backend.alarmSyncObs d.γB d.P W Pk Pr d.be qo S (r.insert go!"alarm" (alarmBk Sb)) Q }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.NewAlarmStore)) (Val #lg))
      (Val #ab))
  {{ (a : Loc) (err : GoInterface), RET (PairV #a #err); ⌜err = GoInterface.nil ∧ a ≠ null⌝ ∗
      backend.bOpen d.γB qo ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB S (r.insert go!"alarm" (alarmBk Sb)) ∗ Q ∗
      backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      isAlarmStore a PA ∗ alarmSt a d.be Sb ∗ alarmApplyOk a PA }}

end spec

end EtcdGrove
end Perennial
