/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdmain/startEtcd.lean`: `embed.StartEtcd`'s spec at `ownStart`, the second `Validate` by
`etcdmain.ownStart_Validate`. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.osutil.RegisterInterruptHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdmain.startEtcd
public import Spec.go_etcd_io.etcd.server.v3.embed.StartEtcd
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__Err
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- A map whose one key is `x` has one key. -/
private theorem keys_one {m : GMap GoString Unit} {x : GoString} (h : ∀ k, k ∈ [x] ↔ (m !! k).isSome) : GMap.size m ≤ 2 ^ 62 := by
  have hp : m.domList.Perm [x] := (List.perm_ext_iff_of_nodup (GMap.nodup_dom_list m) (by simp)).2
    (fun k => (GMap.mem_dom_list m k).trans (h k).symm)
  rw [GMap.size_eq_dom_list_length, hp.length_eq, List.length_singleton]; decide

theorem etcdmain.startEtcd.wp_proof (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Er : GoInterface → IProp GF) (G W : Loc → IProp GF)
    (hW : ∀ srv, W srv ⊢ W srv ∗ etcdmain.serverRuns srv)
    (wp_StartEtcd : embed.StartEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W)
    (wp_Validate : etcdmain.ownStart_Validate.law (GF := GF) (hG := hG))
    (wp_Register : osutil.RegisterInterruptHandler.spec (GF := GF) (hG := hG))
    (wp_StopNotify : EtcdServer.StopNotify.law (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.spec (GF := GF) (hG := hG))
    (wp_Err : embed.Etcd.Err.spec (GF := GF) (hG := hG)) :
    etcdmain.startEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W := by
  intro _ Fm s d ws R qc D hverify hm hmem g σ0 ec r c
  obtain ⟨I, hI⟩ : ∃ I : Config → IProp GF, I = fun c => iprop(etcdmain.ownStart s ws R qc D g σ0 ec r c ∗
    Ap (etcdmain.startURLs s).listenPeer ∗ Ac (netutil.peerURLOf s.vals.listenClient) ∗ £ 10 ∗ Fm) := ⟨_, rfl⟩
  -- the second `Validate`
  have hvalid : ∀ c : Config,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ I c }}
        (App (Val (ec @!! go.GoType.PointerType Config.ty @!! go!"Validate")) (Val #()))
      {{ (c' : Config), RET #GoInterface.nil; I c' }} := by
    subst hI
    intro c1
    iintro %Φ ⟨#Hpkg, Hs, Hap, Hac, Hcrd, HFm⟩ HΦ
    iapply wp_Validate s ws R qc D g σ0 ec r c1 $$ [Hs]
    · iframe Hs
      ihave #He := _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit_of_isPkgInit $$ Hpkg
      iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit at He
      repeat (isplitr; iPkgInit)
      unfold embed.varsInit
      iexact He
    inext
    iintro %c2 ⟨-, Hs⟩
    iapply HΦ $$ %c2
    dsimp only
    iframe
  -- what `StartEtcd` needs once it is valid
  have hready : ∀ c : Config, I c ⊢ |={⊤}=> ec ↦ c ∗ embed.startReady (etcdmain.startIn s r.gate d) c Ap Ac Er G ∗
      (⌜etcdmain.startCfg s r c⌝ ∗ embed.isCfgRefs c (etcdmain.startURLs s) ∗ zapLoggerOk c.logger') := by
    subst hI
    intro c1
    unfold etcdmain.ownStart etcdmain.ownParsed embed.ownDiscovery flags.ownKeys
    iintro ⟨⟨%Hok, %Hcfg, Hec, #Hlg, Hmu, -, Hrefs, Hdisc, -, Hgate, #HgateLaw, -, Hdir, Hown⟩, Hap, Hac, Hcrd, HFm⟩
    obtain ⟨hso, r0, hs, hkr⟩ := Hok
    icases Hrefs with ⟨Hlp, Hlc, Hlh, Hlm, Haq, Had, Hep, Hcs, -, -, -, ⟨%M1, Hcors, %hM1⟩, ⟨%M2, Hhosts, %hM2⟩⟩
    have hs1 := keys_one hM1
    have hs2 := keys_one hM2
    icases Hdisc with ⟨Hsec, Hauth⟩
    simp only [named]
    ihave %hlm := ownSlice_len _ _ _ $$ Hlm
    ihave %hlh := ownSlice_len _ _ _ $$ Hlh
    ihave %hep := ownSlice_len _ _ _ $$ Hep
    ihave %hcs := ownSlice_len _ _ _ $$ Hcs
    have hok := hm.cfgOk hso hs hkr Hcfg (by have := hlm.1; rw [hm.metrics] at this; simp only [embed.urlsSt, ↓reduceIte, List.length_nil] at this; word)
      (by have := hlh.1; rw [hm.httpUrls] at this; simp only [embed.urlsSt, ↓reduceIte, List.length_nil] at this; word)
      (by have := hep.1; simp only [List.length_nil] at this; word) (by have := hcs.1; simp only [List.length_nil] at this; word)
    obtain ⟨elp, elc, elm, eap, eac, eep, ecr, ehw, esc, eau⟩ : c1.ListenPeerUrls' = r.listenPeer ∧ c1.ListenClientUrls' = r.listenClient ∧
        c1.ListenMetricsUrls' = r.listenMetrics ∧ c1.AdvertisePeerUrls' = r.advertisePeer ∧ c1.AdvertiseClientUrls' = r.advertiseClient ∧
        c1.DiscoveryCfg'.ConfigSpec'.Endpoints' = r.endpoints ∧ c1.CORS' = r.cors ∧ c1.HostWhitelist' = r.hosts ∧
        c1.DiscoveryCfg'.ConfigSpec'.Secure' = r.secure ∧ c1.DiscoveryCfg'.ConfigSpec'.Auth' = r.auth := by
      rw [hkr.2.2.1, hkr.2.2.2.1, ← hs.discovery.1, ← hs.discovery.2]
      obtain ⟨c0, h0, rfl⟩ := Hcfg
      unfold embed.sameButLogging at h0
      rw [h0]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ipersist Hlp
    ipersist Hlc
    ipersist Hlm
    ipersist Haq
    ipersist Had
    ipersist Hep
    ipersist Hcors
    ipersist Hhosts
    ipersist Hsec
    ipersist Hauth
    ihave #Hrefs : embed.isCfgRefs c1 (etcdmain.startURLs s) $$ []
    · unfold embed.isCfgRefs etcdmain.startURLs
      simp only [named]
      rw [elp, elc, elm, eap, eac, eep, ecr, ehw, esc, eau]
      iframe #
      isplitr
      · ipureintro; exact hs1
      ipureintro; exact hs2
    ihave #Hgate' := Hgate
    ihave #HgateLaw1 := HgateLaw
    iunfold etcdmain.gateLaw at HgateLaw1
    icases HgateLaw1 with ⟨-, #HgateLaw1⟩
    icases HgateLaw1 $$ %serverGateKnown %s.gates %(⟨serverFeatures_registered, serverGate_featureLabelsOk⟩) Hgate' with ⟨#Hfg, -⟩
    imod hmem g σ0 r0 _ r c1 hs hkr Hcfg $$ [Hdir Hown Hcrd HFm] with ⟨#Hover, Hask⟩
    · iframe Hdir Hown Hcrd HFm; iframe #
      rw [hok.gate]; iexact Hfg
    imodintro
    iframe Hec
    isplitl [Hmu Hap Hac Hask]
    · unfold embed.startReady
      simp only [named]
      rw [embed.serverAskSrc_static rfl]
      iframe Hmu Hap Hac Hask; iframe #
      isplitr
      · ipureintro; exact hok
      isplitr
      · have hr : embed.isCfgRefs (GF := GF) (hG := hG) c1 (etcdmain.startURLs s) (etcdmain.startURLs s).endpoints =
            embed.isCfgRefs c1 (etcdmain.startURLs s) := rfl
        rw [hr]; iexact Hrefs
      rw [hok.gate]; iexact Hfg
    iframe #
    ipureintro; exact Hcfg
  subst hI
  wp_start as ⟨Hs, #Hpkg, #Hos, Hap, Hac, HFm⟩
  -- ten of the steps before the call give a later credit each, for the member's boot (`memberStart.law`)
  wp_auto_lc 10
  ihave Hlc : £ 10 $$ [Hlc1 Hlc2 Hlc3 Hlc4 Hlc5 Hlc6 Hlc7 Hlc8 Hlc9 Hlc10]
  · iapply (lc_split (n := 9) (m := 1)).2; iframe Hlc10
    iapply (lc_split (n := 8) (m := 1)).2; iframe Hlc9
    iapply (lc_split (n := 7) (m := 1)).2; iframe Hlc8
    iapply (lc_split (n := 6) (m := 1)).2; iframe Hlc7
    iapply (lc_split (n := 5) (m := 1)).2; iframe Hlc6
    iapply (lc_split (n := 4) (m := 1)).2; iframe Hlc5
    iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc4
    iapply (lc_split (n := 2) (m := 1)).2; iframe Hlc3
    iapply (lc_split (n := 1) (m := 1)).2; iframe
  wp_apply wp_StartEtcd ec c _ _ _ hverify hvalid hready $$ [Hs Hap Hac Hlc HFm] as %e %err %c' ⟨Hec, ⟨%Hc, #Hrefs, #Hlg⟩, Hres⟩
  · iframe
  try wp_auto
  icases Hres with (⟨%hn, ⟨%srv, Hst, HW⟩⟩ | ⟨%hn, Her⟩)
  rotate_left
  · obtain ⟨rfl, hn⟩ := hn
    cases err with
    | nil => exact absurd rfl hn
    | ok ei => ?_
    try wp_auto
    iapply HΦ
    unfold etcdmain.startRet
    iexists r, c'
    iframe Hec; iframe #
    isplitr
    · ipureintro; exact Hc
    iright
    iframe Her
    ipureintro; exact hn
  subst hn
  iunfold embed.etcdStarted at Hst
  icases Hst with ⟨%γ, #Hrun, Hh⟩
  icases hW srv $$ HW with ⟨HW, #Hsr⟩
  unfold etcdmain.serverRuns
  icases Hsr with ⟨#Hrd, ⟨%dch, #Hdn, #Hdc⟩, -⟩
  ihave #Hrun1 := Hrun
  iunfold embed.etcdRunning at Hrun1
  icases Hrun1 with ⟨#Hshared, -, #Hsrv⟩
  iunfold embed.etcdShared at Hshared
  simp only [named]
  try wp_auto
  wp_apply wp_Register _ $$ []
  · iapply _root_.Perennial.go_etcd_io.etcd.pkg.v3.osutil.handlerOnce_quiet
  try wp_auto
  wp_apply wp_ReadyNotify srv $$ [] as %rdc ⟨%γr, #Hrc⟩
  · iexact Hrd
  try wp_auto
  wp_apply wp_StopNotify srv dch $$ []
  · iexact Hdn
  try wp_auto
  ihave #Hdc1 := Hdc
  iunfold srvDoneChan at Hdc1
  icases Hdc1 with ⟨%γd, %Qd, #Hdc1⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rdc, γr
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hrc
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hrc
    iintro -
    try wp_auto
    wp_apply wp_StopNotify srv dch $$ []
    · iexact Hdn
    try wp_auto
    icases Hshared with ⟨-, -, -, -, -, ⟨%errc, #Hef, #Herrc⟩⟩
    wp_apply wp_Err e DFrac.discard errc $$ [] as -
    · iexact Hef
    try wp_auto
    iapply HΦ
    unfold etcdmain.startRet
    iexists r, c'
    iframe Hec; iframe #
    isplitr
    · ipureintro; exact Hc
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hh HW
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, γd
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hdc1
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hdc1
    iintro -
    try wp_auto
    wp_apply wp_StopNotify srv dch $$ []
    · iexact Hdn
    try wp_auto
    icases Hshared with ⟨-, -, -, -, -, ⟨%errc, #Hef, #Herrc⟩⟩
    wp_apply wp_Err e DFrac.discard errc $$ [] as -
    · iexact Hef
    try wp_auto
    iapply HΦ
    unfold etcdmain.startRet
    iexists r, c'
    iframe Hec; iframe #
    isplitr
    · ipureintro; exact Hc
    ileft
    isplitr
    · ipureintro; rfl
    iframe Hh HW
  iapply BigAndL.bigAndL_nil.2
  try itrivial

end proof
end EtcdGrove
end Perennial
