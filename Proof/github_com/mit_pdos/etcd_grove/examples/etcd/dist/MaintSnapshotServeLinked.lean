/- The translated Serve method with the Snapshot entry on the very
address used by ordinary Maintenance, KV, Lease and Watch. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashFactoryLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceCallsLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck etcd_dist
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [clientSem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]


open backend.SnapshotPipe

theorem etcd_dist.Serve_dist.wp_Serve_snapshot
    [ExtSemantics netExt] [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [_root_.Perennial.net.Assumptions] [ErrorStringLeaf]
    [ThreadBoundLe GF (2 ^ 28)] [ReceiptBoundLe GF (2 ^ 48)] [π : NetProtoGS]
    (s : Loc) (a : GoString) (ρ : ReqNames) (E : apply.AEnv GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (mid : w64)
    (Γ : DistView) (wl : Option KVWl) (γn : NetNames GF)
    (hauth : Γ.auth = false) (hau : ρ.kv.au = false)
    (hk : kvCongr ρ.rd.kv Γ.kv) (HL : srvLevels (GF := GF))
    (Hms : v3rpc.ServerMethodSets) (Hbuq : apply.backendUnderQuota) (Hfit : grpcRepliesFit)
    (L : IProp GF) [Persistent L] (leaseEntries : ServesLeaseAt s E ρ Γ mid L)
    (kaReady : KaReadyAt s E Γ L)
    (γ : ServerRaftNames) (hm : v3rpc.memberOf γ Γ.kv ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true)
    (d : mvcc.KBReal) (dq : DFrac) (γp : WTNames) (qo : Qp)
    (accept : backend.Data → Nat → Prop) (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (N : Namespace) (γslot : GName)
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ) (fl : Nat → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk cfg.Logger' ∗
      ⌜(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
        cfg.WatchProgressNotifyInterval' = 0 ∧ E.authMode ≠ .any ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a
        (withSnapshot (etcdSvcMaintW Γ wl mid (hashAnswerOk γ Γ.kv) fl) accept digest)) ∗
      srvBeRO d ∗ srvWTPool E γp ∗ observedBackend d accept ∗
      threadPool.isThreadPoolL N 1 γslot (callResources E d dq qo) ∗
      kvWlIs ρ.kv wl ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
      srvWatchBuilt s E ∗ srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      srvVerPool s E ∗ □ v3rpc.defragCallee s (defragCall s E) ∗ client.rangeFloorOk E fl }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve))
      (Val #s)) (Val #a))
  {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hcfg, Ha, #Hro, #Hwt, #Hreg, #Hslots, #Hpin, #Hreq, #Hread, #Hlb,
    #Hpool, #Hrev, #Hsf, #Hlr, #Hcca, Hrr, Hpc, Hwb, Hlg, Hbemu, Hgo, #Hv, #Hdef, #Hfl⟩ HΦ
  let base := etcdSvcMaintW Γ wl mid (hashAnswerOk (GF := GF) γ Γ.kv) fl
  iapply etcd_dist.Serve_dist.wp_Serve_maintenance_with s a ρ E cfg mid Γ wl γn hauth hau hk HL
    Hms Hbuq Hfit L leaseEntries kaReady γ hm hc hprop happly fl (withSnapshot base accept digest)
    $$ [Hz Hcfg Ha Hrr Hpc Hwb Hlg Hbemu Hgo] HΦ
  iframe Hpkg Hz Hcfg Ha Hpin Hreq Hread Hlb Hpool Hrev Hsf Hlr Hcca Hrr Hpc Hwb Hlg Hbemu Hgo Hv Hdef Hfl
  iintro %c Hregistration Hbase
  have HT : 6 ≤ threadBound GF := by
    have := HL
    unfold srvLevels srvLevelK srvRevokeK at this
    omega
  haveI : ThreadBoundLe GF (2 ^ 29) := ⟨by
    have := ThreadBoundLe.le (GF := GF) (2 ^ 28)
    omega⟩
  imod snapshot_served_at s E ρ wl c d dq γp qo accept digest hashState hNew.server hdigest N γslot HT
    $$ [Hregistration] with Hsnapshot
  · iframe Hreq Hread Hregistration Hro Hwt Hreg Hrev Hv Hslots
    repeat first | isplitr | iPkgInit
  imodintro
  iapply serves_withSnapshot base accept digest c $$ [$Hbase $Hsnapshot]

end Perennial.EtcdGrove
end
