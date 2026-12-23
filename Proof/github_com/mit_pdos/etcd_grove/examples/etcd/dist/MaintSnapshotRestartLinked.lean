/- Serve Snapshot after a one-voter restart. The restored server publishes
both the backend observation and the slots for concurrent downloads. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotServeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.SnapshotPoolLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.ClusterStartClock
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintDefragCalleeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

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

/-- Use the election domain returned by clusterStartDC_tie_at. No
restriction on sending or receiving snapshots is assumed of the network. -/
theorem snapshotEligible_of_start (d : Deployment) (hd : d.WellFormed)
    (γ : SrvRaft) (id opened : w64)
    (hcl : γ.vs = distPs d ∧ γ.cl.leaderIds = GMap.listToSet (distPs d))
    (hid : d.ids = [id]) (hi : 1 ≤ uint.nat opened) :
    eligible γ opened := by
  have hp : distPs d = [id] :=
    List.perm_singleton.1 ((BootGoD.distPs_perm hd).trans (by rw [hid]))
  exact ⟨⟨hi, id, hcl.1.trans hp⟩, id, by rw [hcl.2, hp]⟩

/-- The restart's live server supports both Defragment and Snapshot.
The latter serves only images acceptable to the one-voter restore. -/
theorem etcd_dist.Serve_dist.wp_Serve_snapshot_restart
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
    (γ0 : SrvRaft) (opened : w64) (h : eligible γ0 opened)
    (digest : List w8 → List w8)
    (hashState : GoInterfaceOk → List w8 → IProp GF)
    (hNew : hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ) (fl : Nat → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk cfg.Logger' ∗
      ⌜(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
        cfg.WatchProgressNotifyInterval' = 0 ∧ E.authMode ≠ .any ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a
        (withSnapshot (etcdSvcMaintW Γ wl mid (hashAnswerOk γ Γ.kv) fl) restore.oneVoterImage digest)) ∗
      etcd_dist.server.srvLiveDf s E ∗ snapshotReady γ0 opened E ∗
      kvWlIs ρ.kv wl ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
      srvWatchBuilt s E ∗ srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      srvVerPool s E ∗ client.rangeFloorOk E fl }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve))
      (Val #s)) (Val #a))
  {{ (err : GoInterface), RET #err; True }} := by
  simp only [snapshotReady, h, ↓reduceIte]
  iintro %Φ ⟨#Hpkg, Hz, Hcfg, Ha, #Hlive, ⟨%d, %N, %γslot, %q, #Hro, #Hreg, #Hslots⟩,
    #Hpin, #Hreq, #Hread, #Hlb, #Hpool, #Hrev, #Hsf, #Hlr, #Hcca,
    Hrr, Hpc, Hwb, Hlg, Hbemu, Hgo, #Hv, #Hfl⟩ HΦ
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hdef := maintDefrag_callee EtcdServer.wp_Defragment s E $$ [$Psrv $Hlive]
  iunfold etcd_dist.server.srvLiveDf at Hlive
  icases Hlive with ⟨-, %γp, #Hwt⟩
  iapply etcd_dist.Serve_dist.wp_Serve_snapshot s a ρ E cfg mid Γ wl γn hauth hau hk HL
    Hms Hbuq Hfit L leaseEntries kaReady γ hm hc d (.own (epochShare (1 : Qp).half.half.half))
    γp (epochShare q) restore.oneVoterImage digest hashState hNew hdigest N γslot hprop happly fl
    $$ [Hz Hcfg Ha Hrr Hpc Hwb Hlg Hbemu Hgo] HΦ
  iframe Hpkg Hz Hcfg Ha Hro Hwt Hreg Hslots Hpin Hreq Hread Hlb Hpool Hrev Hsf Hlr Hcca
    Hrr Hpc Hwb Hlg Hbemu Hgo Hv Hdef Hfl

end Perennial.EtcdGrove
end
