/- The member and its Maintenance client use the same gRPC address
protocol, including the existing KV, Lease and Watch entries. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashSampleLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ServeKvNRLinked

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

theorem etcd_dist_client.wp_RunMaint_at
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.cache.v3.Assumptions] [π : NetProtoGS]
    (γ : ServerRaftNames) (Γ : DistView) (wl : Option KVWl) (ha : Γ.auth = false) :
    etcd_dist_client.RunMaint.spec (GF := GF) (fun a => iprop(∃ (mid : w64) (fl : Nat → IProp GF),
      etcdAddrAtMaintW (Gg := hG.goose_globalGS) (π := π) a Γ wl mid (hashAnswerOk γ Γ.kv) fl)) := by
  intro eps addrs loops rounds hV Htb hne Hok
  iintro %Φ ⟨#Hpkg, Hlt, #Heps, #Hmembers⟩ HΦ
  iapply (etcd_dist_client.wp_RunMaint_committed γ Γ.kv eps addrs loops rounds hV Htb hne Hok)
    $$ [$Hpkg $Hlt $Heps] HΦ
  iapply (BigSepL.bigSepL_mono (fun {_ _} _ => ?_)) $$ Hmembers
  iintro ⟨%mid, %fl, #Ha⟩
  iapply maintService_of_addr _ Γ wl mid (hashAnswerOk γ Γ.kv) fl ha $$ Ha

/-- The registration callback is proved from the running member. The
caller supplies the lease contracts appropriate to this deployment,
the GET protocol facts, and the backend's call contract. -/
theorem etcd_dist.Serve_dist.wp_Serve_maintenance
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
    (hprop : alarmListProposable s E ρ) (happly : alarmListApplied E ρ) (fl : Nat → IProp GF) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart ∗
      zapLoggerOk cfg.Logger' ∗
      ⌜(cfg.TracerOptions' = slice.nil ∧ cfg.EnableDistributedTracing' = false) ∧
        cfg.WatchProgressNotifyInterval' = 0 ∧ E.authMode ≠ .any ∧ cfg.MaxTxnOps' = W64 128⌝ ∗
      etcdAddrAtMaintW (Gg := hG.goose_globalGS) (π := π) a Γ wl mid (hashAnswerOk γ Γ.kv) fl ∗
      kvWlIs ρ.kv wl ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvAuthLb s E ∗
      srvRunPool s E ρ.rd ∗ srvRevokeBuilt s E ∗ srvServeFacts s E cfg ∗ L ∗
      srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false ∗
      etcdstart.memberReadSlots s ρ.rd ∗ etcdstart.srvPeerCtl γn s mid ∗
      srvWatchBuilt s E ∗ srvLgReader s ∗ srvBemuReader s ∗ srvGoRes s ∗
      srvVerPool s E ∗ □ v3rpc.defragCallee s (defragCall s E) ∗ client.rangeFloorOk E fl ∗ etcdhttp.verSrvOk s }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Serve))
      (Val #s)) (Val #a))
  {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ ⟨#Hpkg, Hz, ⟨%Htos, %Hwpi, %Hany, %Hmto⟩, #Ha, #Hpin, #Hreq, #Hread, #Hlb,
    #Hpool, #Hrev, #Hsf, #Hlr, #Hcca, Hrr, Hpc, Hwb, Hlg, Hbemu, Hgo, #Hv, #Hdef, #Hfl, #Hver⟩ HΦ
  ihave #Hpv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
  · iPkgInit
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #HpinM : kvWlIsM ρ.kv.au ρ.kv wl $$ []
  · rw [hau, kvWlIsM_false]; iexact Hpin
  iunfold etcdAddrAtMaintW at Ha
  icases Ha with ⟨%σ, #Hga⟩
  let Svc := etcdSvcMaintW Γ wl mid (hashAnswerOk (GF := GF) γ Γ.kv) fl
  ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto a Svc $$ Hga
  iapply (wp_ServeAt_maintenance s a P P' E ρ ρ.rd wl cfg (fun _ _ _ => iprop(True)))
    $$ [Hz Hwb Hlg Hbemu Hgo Hrr Hpc]
  · iframe Hz Hwb Hlg Hbemu Hgo
    iframe #
    isplitr
    · ipureintro
      exact ⟨Htos, Hwpi, Hms, Hbuq, Hany, ThreadBoundLe.le (GF := GF) (2 ^ 28), Hmto⟩
    iintro %gs %lis %cid %mid' %R Hup
    imod Serve_dist.servesOff_maintenance Serve_dist.kvNRim_law_of Hms s a ρ E cfg mid Γ wl γn
        gs lis cid mid' R hauth hau hk HL L leaseEntries kaReady γ hm hc hprop happly fl $$ [Hrr Hpc Hup]
      with ⟨%c, %svcs, Hnew, Hlis, %Hnd, Hsv⟩
    · iframe Hrr Hpc Hup; iframe #
    imodintro
    isplitl [Hnew Hlis Hsv]
    · iexists Svc
      iapply grpcServeTok_at
      iunfold grpcServeTokAt
      iexists c, svcs
      isplitl [Hnew]; · iexact Hnew
      isplitl [Hlis]; · iexact Hlis
      isplitr; · ipureintro; exact Hnd
      isplitr; · ileft; ipureintro; exact Hfit
      isplitr
      · iexists inferInstance, π, σ
        iexact Hga
      iexact Hsv
    itrivial
  inext
  iintro %err -
  iapply HΦ
  itrivial

end Perennial.EtcdGrove
end
