/- I-B. EtcdServer.restoreAlarms with a linear observation at the locked writer. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__restoreAlarms
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchSyncObs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RbUpdS

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-B. Create the alarm bucket at the client’s rest predicate, then observe the synced writer. -/
abbrev EtcdServer.restoreAlarms.specObs : Prop :=
  ∀ (s lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp) (a0 : Loc) (dq : DFrac)
    (S : GoString → Prop) (r : GMap GoString backend.BktData)
    (Pr : GMap GoString backend.BktData → IProp GF) (Q : IProp GF) (Sb : AlarmSet),
  S go!"alarm" → d.P.has mvcc.alarmBI → CorruptionCheck.noSpaceOnly Sb →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗
      srvBeAddr s ↦{dq} (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be :
          GoInterface) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ backend.wbTok d.γB ∗
      backend.wbTok d.γB ∗ backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbPart d.γB S r ∗ backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      srvAlarmStoreAddr s ↦ a0 ∗ ⌜(r.lookup go!"alarm").getD ∅ = alarmBk Sb ∧ Sb.Nodup⌝ ∗
      backend.rbUpdS Pr S r (r.insert go!"alarm" ((r.lookup go!"alarm").getD ∅)) ∗
      backend.alarmSyncObs d.γB d.P W Pk Pr d.be qo S (r.insert go!"alarm" (alarmBk Sb)) Q }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"restoreAlarms")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ backend.bOpen d.γB qo ∗
      backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB S (r.insert go!"alarm" (alarmBk Sb)) ∗ Q ∗ backend.rbClaimToks d.γB d.P (· = go!"alarm") ∗
      srvBeAddr s ↦{dq} (interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be :
          GoInterface) ∗
      ∃ a : Loc, ⌜a ≠ null⌝ ∗ srvAlarmStoreAddr s ↦ a ∗
        isAlarmStore a CorruptionCheck.noSpaceOnly ∗ alarmSt a d.be Sb ∗ alarmApplyOk a CorruptionCheck.noSpaceOnly }}

end spec

end EtcdGrove
end Perennial
