/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorStorageVersion.lean` (`server.go`), over its body (#102 item 11
stage 2, 2026-12-22): the adapter's methods as the monitor's server (`version.storageServerOk`, private below), then the loop: a select on
the interval, the cluster version's change and `stopping`, then a round of the monitor. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetDowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__UpdateStorageVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__UpdateStorageVersionIfNeeded
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.NewMonitor
public import Spec.go_etcd_io.etcd.pkg.v3.notify.Notifier__Receive
public import Perennial.Spec.time.After
public import Spec.go_uber_org.zap.Logger__Info
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageMonitorDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What the monitor's goroutine holds for a use of the backend: the reader slot of `s.bemu`, its half of the session's state, its receipt. -/
private abbrev monTok (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (r : GName) : IProp GF :=
  iprop(srvBemuReaderAt s E.γbe E.γlv ∗ srvMonTok γp r)

/-- **The adapter of the server `s`, as the storage version monitor's server** (`version.storageServerOk`). -/
private theorem adapterStorageOk [ReceiptBoundLe GF (2 ^ 48)]
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hGSV : serverVersionAdapter.GetStorageVersion.specLend (GF := GF) (hG := hG))
    (hUSV : serverVersionAdapter.UpdateStorageVersion.spec (GF := GF) (hG := hG))
    (va s cl lg : Loc) (st : GoInterface) (E : apply.AEnv GF) (γp : WTNames) (r : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗ srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ rnStorageAddr (srvRAddr s) ↦□ st ∗
      srvBkLend E.γbe (srvMonTok γp r) ∗ srvWTPool E γp ⊢
    version.storageServerOk (monTok s E γp r)
      (interface.mkOk (go.GoType.PointerType serverVersionAdapter.ty) #va) := by
  iintro ⟨#Hpkg, #Hva, #Hcl, #Hisc, #Hlgf, #Hlgok, #Hst, #Hlend, #Hpool⟩
  unfold monTok
  iunfold version.storageServerOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ !> HT HΦ
    wp_apply hGCV va s cl $$ [] as %cv Hcv
    · iframe #
    iapply HΦ
    iframe
  isplitr
  · iintro !> %Φ !> ⟨Hbm, HT⟩ HΦ
    wp_apply hGSV va s lg E.γbe E.γlv (srvMonTok γp r) $$ [Hbm HT] as %p ⟨Hbm, HT, Hp⟩
    · iframe #; iframe Hbm HT
    iapply HΦ
    iframe Hbm HT
    icases Hp with (%Hp | ⟨-, Hp⟩)
    · ileft; ipureintro; exact Hp
    · iright; iexact Hp
  isplitr
  · iintro !> %Φ !> HT HΦ
    iapply wp_fupd
    wp_apply hGDI va s cl $$ [] as %d Hd
    · iframe #
    icases Hd with ⟨%tv, %en, Hd, -⟩
    ipersist Hd
    imodintro
    iapply HΦ
    iframe HT
    iright
    iexists tv, en
    iexact Hd
  · iintro !> %x %o %hx %Φ !> ⟨Hbm, HT⟩ HΦ
    wp_apply hUSV va s lg st E γp (srvMonTok γp r) x o hx $$ [Hbm HT] as %err ⟨Hbm, HT⟩
    · iframe #; iframe Hbm HT
    iapply HΦ
    iframe

set_option hygiene false in
/-- A round, after the interval or a change of the cluster's version: `monitor.UpdateStorageVersionIfNeeded()`. -/
local macro "monitor_round" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hUpd (monTok s E γp r) m _ $$ [HT] as HT
  · iframe #; iframe HT
  (try wp_auto)
  wp_for_post
  iframe
  unfold named
  iframe))

set_option maxRecDepth 8000 in
theorem EtcdServer.monitorStorageVersion.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hNM : version.NewMonitor.spec (GF := GF) (hG := hG))
    (hUpd : version.Monitor.UpdateStorageVersionIfNeeded.spec (GF := GF) (hG := hG))
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hGSV : serverVersionAdapter.GetStorageVersion.specLend (GF := GF) (hG := hG))
    (hUSV : serverVersionAdapter.UpdateStorageVersion.spec (GF := GF) (hG := hG))
    (hRcv : notify.Notifier.Receive.spec (GF := GF) (hG := hG))
    (hAfter : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    EtcdServer.monitorStorageVersion.spec (GF := GF) (hG := hG) := by
  intro _ on s E ρ γr γp r
  wp_start as ⟨#Hreq, #Hrd, #HlgOk, Hres, #Hpool, #Hreg, HWmon, Hrun, #HrP, G1⟩
  iunfold srvSVRes at Hres
  icases Hres with ⟨Hbm, -, ⟨%nf, #Hnf, Hnr⟩, ⟨%st, #Hst⟩⟩
  ihave #Hlend := srvBkLend_of_pool E γp r $$ []
  · iframe #
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  ihave #Hreq' := (isServerReqM_split on s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hisc, -, -⟩
  ihave #Hrd' := Hrd
  iunfold isServerReadM at Hrd'
  icases Hrd' with ⟨%vd, #Hvd⟩
  iunfold srvReadFieldsAtM at Hvd
  icases Hvd with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    #Hstpf, #Hstpc, -, -, -⟩
  iunfold stopChan at Hstpc
  icases Hstpc with ⟨%γs, #Hstop⟩
  ihave #Hstop' := Hstop
  iunfold ownStopChan at Hstop'
  icases Hstop' with ⟨%γch, #Hint, -⟩
  ihave Hinit : (srvInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, %dv, #Hdv⟩⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hvp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Htp : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hnp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  wp_auto_lc 1
  -- `lg := s.Logger()`, with a slot of `lgMu`'s pool
  imod raftPool_borrowL (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hlc1 G1] with ⟨Hlr, Hloan⟩
  · iframe Hlc1 G1; iexact HrP
  wp_apply hLg s l $$ [Hlr] as ⟨-, Hlr⟩
  · iframe #; iframe Hlr
  iapply fupd_wp
  imod raftLoanL_giveBack (srvLgReader s) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hloan Hlr] with G1
  · iframe
  imodintro
  (try wp_auto)
  ipersist s
  ipersist lg
  -- `serverversion.NewMonitor(lg, NewServerVersionAdapter(s))`
  wp_func_call
  wp_call
  (try wp_auto)
  wp_alloc va as Hva
  wp_auto
  ipersist Hva
  ihave #HvaS : structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s $$ []
  · iStructNamed Hva; iexact EtcdServer
  ihave #Hsv := adapterStorageOk hGCV hGDI hGSV hUSV va s vq.cluster l st E γp r $$ []
  · iframe #
  wp_apply hNM l _ $$ [] as %m #Hm
  · iframe #
  (try wp_auto)
  ipersist monitor
  ihave IH : iprop(notifyReader nf ∗ monTok s E γp r ∗ levelTok 1) $$ [Hnr Hbm HWmon Hrun G1]
  · unfold monTok srvMonTok
    iframe
  wp_for_core
  (try wp_auto)
  (try cleanup_bool_decide)
  (try wp_auto)
  icases IH with ⟨Hnr, HT, G1⟩
  wp_apply (_root_.Perennial.time.After.spec_pkgInit hAfter dv) as %ch1 %γ1 #Hch1
  (try wp_auto)
  wp_apply +noauto hRcv nf $$ [Hnr] as %ch0 ⟨Hnr, #Hch0⟩
  · iframe #; iframe Hnr
  wp_auto_lc 2
  iunfold notifyChan at Hch0
  icases Hch0 with ⟨%γ0, #Hch0⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-time.After(monitorVersionInterval)`
    simp only [chan.blockingClausePre]
    iexists _root_.Perennial.time.Time, inferInstance, inferInstance, inferInstance, inferInstance, ch1, γ1
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Hch1
    iapply bag_recv_au γ1 ch1 _ _ $$ [$Hlc1 $Hlc2] Hch1
    inext
    iintro %t -
    monitor_round
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-s.clusterVersionChanged.Receive()`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch0, γ0
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hch0
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hch0
    iintro -
    monitor_round
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-s.stopping`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, vd.stopping, γs
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstop
    iapply stop_chan_receive _ _ _ _ _ $$ Hstop
    iintro -
    (try wp_auto)
    wp_apply hInfo l _ _ $$ []
    · iframe #
    (try wp_auto)
    wp_for_post
    iapply HΦ
    unfold monTok srvMonTok
    icases HT with ⟨-, -, Hrun⟩
    iframe Hrun G1
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
