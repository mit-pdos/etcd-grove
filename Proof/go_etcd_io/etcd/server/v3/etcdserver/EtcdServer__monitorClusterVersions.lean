/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__monitorClusterVersions.lean` (`server.go`), over its body
(#102 item 11, 2026-12-22): the adapter's methods as the monitor's server (`version.monitorServerOk`, private below), then
the loop: a select on the first commit in the term, the interval and `stopping`; on the leader, a round of the monitor.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorClusterVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Leader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetDowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__GetMembersVersions
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__UpdateClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.NewMonitor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__UpdateClusterVersionIfNeeded
public import Spec.go_etcd_io.etcd.pkg.v3.notify.Notifier__Receive
public import Perennial.Spec.time.After
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopChan
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.VersionPeersNet
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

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

/-- **The adapter of the server `s`, as the version monitor's server** (`version.monitorServerOk`): what its goroutine
holds is `GoAttach`'s reader slot and a level. -/
private theorem adapterServerOk
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hGMV : serverVersionAdapter.GetMembersVersions.spec (GF := GF) (hG := hG))
    (hUCV : serverVersionAdapter.UpdateClusterVersion.spec (GF := GF) (hG := hG))
    (on : Bool) (va s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γg : GoNames) (hon : ρ.kv.au = on) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
      srvMonitorPermitM on s E ρ ∗ isServerReadM on s E γr ∗ srvRevokeBuilt s E ∗ □ (|==> idCred ρ.ids 1) ∗
      srvPeerRt s ⊢
    version.monitorServerOk iprop(srvWgReaderAt s γg ∗ levelTok 1)
      (interface.mkOk (go.GoType.PointerType serverVersionAdapter.ty) #va) := by
  subst hon
  iintro ⟨#Hpkg, #Hva, #Hperm, #Hrd, #Hrvk, #HNR, #Hprt⟩
  ihave #Hperm' := Hperm
  iunfold srvMonitorPermitM at Hperm'
  icases Hperm' with ⟨#Hreq, #HlgOk, ⟨%lid, #Hmid, -⟩⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  ihave #Hreq' := (isServerReqM_split ρ.kv.au s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, #Het, #Htm, -, -, -, -, -, -, #Hcl, -, #Hpeers, -⟩
  iunfold srvPeersOk at Hpeers
  icases Hpeers with ⟨-, #Hisc, -, #Hpu⟩
  ihave ⟨%U, #Hrc, #Hpok⟩ := verPeersOk_of_srvPeerUrls _ _ $$ Hpu
  iunfold version.monitorServerOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ !> HT HΦ
    wp_apply hGCV va s vq.cluster $$ [] as %cv Hcv
    · iframe #
    iapply HΦ
    iframe
  isplitr
  · iintro !> %Φ !> HT HΦ
    iapply wp_fupd
    wp_apply hGDI va s vq.cluster $$ [] as %d Hd
    · iframe #
    icases Hd with ⟨%tv, %en, Hd, %hten⟩
    ipersist Hd
    imodintro
    iapply HΦ
    iframe HT
    iright
    iexists tv, en
    iframe Hd
    ipureintro; exact hten
  isplitr
  · iintro !> %Φ !> HT HΦ
    wp_apply hGMV va s vq.cluster l U lid vq.electionTicks vq.tickMs $$ [] as %m Hm
    · iframe #
    iapply HΦ
    iframe HT
    iunfold verMembers at Hm
    iexact Hm
  · iintro !> %ver %hver %Φ !> ⟨Hwg, G1⟩ HΦ
    wp_apply hUCV ρ.kv.au va s ver E ρ γr γg $$ [Hwg G1] as ⟨Hwg, G1⟩
    · iframe #; iframe Hwg G1
      ipureintro; exact ⟨rfl, hver⟩
    iapply HΦ
    iframe

set_option hygiene false in
/-- A round, after `firstCommitInTerm` or the interval: on the leader, `monitor.UpdateClusterVersionIfNeeded()`. -/
local macro "monitor_round" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hLead s as %ld -
  · iframe #
    iunfold srvAtomicU64 at Hlead
    iunfold srvLeadInv
    iexact Hlead
  (try wp_auto)
  wp_apply hMID s lid
  · iframe #
  (try wp_auto)
  by_cases hld : ld = lid
  · rw [decide_eq_true hld]
    (try wp_auto)
    wp_apply hUpd iprop(srvWgReaderAt s γg ∗ levelTok 1) m _ $$ [Hwg G1] as %uerr ⟨Hwg, G1⟩
    · iframe #; iframe Hwg G1
    cases uerr with
    | nil =>
      (try wp_auto)
      wp_for_post
      iframe
      unfold named
      iframe
    | ok ue =>
      (try wp_auto)
      wp_apply hZE as %f0 -
      wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0])
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      (try wp_auto)
      wp_apply hErr l _ _ $$ []
      · iframe #
      (try wp_auto)
      wp_for_post
      iframe
      unfold named
      iframe
  · rw [decide_eq_false hld]
    (try wp_auto)
    wp_for_post
    iframe
    unfold named
    iframe))

set_option maxRecDepth 8000 in
theorem EtcdServer.monitorClusterVersions.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hLead : EtcdServer.Leader.spec (GF := GF) (hG := hG))
    (hNM : version.NewMonitor.spec (GF := GF) (hG := hG))
    (hUpd : version.Monitor.UpdateClusterVersionIfNeeded.spec (GF := GF) (hG := hG))
    (hGCV : serverVersionAdapter.GetClusterVersion.spec (GF := GF) (hG := hG))
    (hGDI : serverVersionAdapter.GetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hGMV : serverVersionAdapter.GetMembersVersions.spec (GF := GF) (hG := hG))
    (hUCV : serverVersionAdapter.UpdateClusterVersion.spec (GF := GF) (hG := hG))
    (hRcv : notify.Notifier.Receive.spec (GF := GF) (hG := hG))
    (hAfter : _root_.Perennial.time.After.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hErr : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    EtcdServer.monitorClusterVersions.spec (GF := GF) (hG := hG) := by
  intro on s E ρ γr γg
  wp_start as ⟨%Hon, #Hperm, #Hrd, #Hrvk, #HNR, Hres, Hwg, G1⟩
  iunfold srvVersionMonitorRes at Hres
  icases Hres with ⟨#Hprt, ⟨%nf, #Hnf, Hnr⟩⟩
  ihave #HrP := srvRevokeBuilt_raftPool s E $$ Hrvk
  ihave #Hperm' := Hperm
  iunfold srvMonitorPermitM at Hperm'
  icases Hperm' with ⟨#Hreq, #HlgOk, ⟨%lid, #Hmid, -⟩⟩
  iunfold srvLoggerOk at HlgOk
  icases HlgOk with ⟨%l, #Hlgf, #Hlgok⟩
  ihave #Hreq' := (isServerReqM_split on s E ρ).1 $$ Hreq
  icases Hreq' with ⟨⟨%vq, #Hvq⟩, -⟩
  iunfold srvReqFieldsAtM at Hvq
  icases Hvq with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlead, -⟩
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
  ihave #Hsv := adapterServerOk hGCV hGDI hGMV hUCV on va s E ρ γr γg Hon $$ []
  · iframe #
  wp_apply hNM l _ $$ [] as %m #Hm
  · iframe #
  (try wp_auto)
  ipersist monitor
  ihave IH : iprop(notifyReader nf ∗ srvWgReaderAt s γg ∗ levelTok 1) $$ [Hnr Hwg G1]
  · iframe
  wp_for_core
  (try wp_auto)
  (try cleanup_bool_decide)
  (try wp_auto)
  icases IH with ⟨Hnr, Hwg, G1⟩
  wp_apply hRcv nf $$ [Hnr] as %ch0 ⟨Hnr, #Hch0⟩
  · iframe #; iframe Hnr
  (try wp_auto)
  wp_apply +noauto (_root_.Perennial.time.After.spec_pkgInit hAfter dv) as %ch1 %γ1 #Hch1
  wp_auto_lc 2
  iunfold notifyChan at Hch0
  icases Hch0 with ⟨%γ0, #Hch0⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- `<-s.firstCommitInTerm.Receive()`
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
    iexact G1
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
