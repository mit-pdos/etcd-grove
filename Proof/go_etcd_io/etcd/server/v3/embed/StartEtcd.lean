/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/StartEtcd.lean`, over the rules of its pieces: `configurePeerListeners`, `configureClientListeners`,
`print`, the deferred function, `servePeers` and `serveClients` are hypotheses. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.StartEtcd
public import Spec.go_etcd_io.etcd.server.v3.embed.print
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Proof.go_etcd_io.etcd.server.v3.embed.StartDeferLaw
public import Proof.go_etcd_io.etcd.server.v3.embed.StartCluster
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__serveMetrics
public import Spec.go_etcd_io.etcd.server.v3.embed.isMemberInitialized
public import Spec.go_etcd_io.etcd.server.v3.embed.parseBackendFreelistType
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__PeerURLsMapAndToken
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InferLocalAddr
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__IsNewCluster
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__ElectionTicks
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getListenPeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getListenClientURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertisePeerURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertiseClientURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getMetricsURLs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.SocketOpts__Empty
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.String

@[expose] public section

set_option linter.unusedVariables false

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_logger

private theorem ptsto_of_eq (l : Loc) (a b : go_etcd_io.etcd.server.v3.config.ServerConfig) (h : a = b) : (l ↦ a : IProp GF) ⊢ l ↦ b := by
  rw [h]

theorem embed.StartEtcd.wp_proof (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Lp Lc : GoInterface → IProp GF) (Er : GoInterface → IProp GF) (G U V W : Loc → IProp GF)
    (hAp : ∀ lus, Ap lus ⊢ ⌜lus.length = 1⌝)
    (hEr : ∀ err, Er err ⊢ ⌜err ≠ GoInterface.nil⌝)
    (hW : ∀ srv, W srv ⊢ W srv ∗ ∃ id : w64, srvMemberIDAddr srv ↦□ id)
    -- what the started server shows to `errHandler`: its `stopping` channel (#102 item 6)
    (hU : ∀ srv, U srv ⊢ U srv ∗ embed.serverStopping srv)
    (hStart : ∀ srv : Loc,
      {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ G srv ∗ threadTok }}
        (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
      {{ RET #(); U srv }})
    (wp_peerListeners : embed.configurePeerListeners.law (GF := GF) (hG := hG) Ap Lp)
    (wp_clientListeners : embed.configureClientListeners.law (GF := GF) (hG := hG) Ac Lc)
    (wp_deferFail : embed.startDefer.lawFail (GF := GF) (hG := hG) Lp Lc)
    (wp_servePeers : embed.Etcd.servePeers.law (GF := GF) (hG := hG) Lp U V)
    (wp_serveClients : embed.Etcd.serveClients.law (GF := GF) (hG := hG) Lc V W)
    (wp_print : embed.print.spec (GF := GF) (hG := hG))
    (wp_startServer : embed.startServer.law (GF := GF) (hG := hG))
    (wp_deferOk : embed.startDefer.lawOk (GF := GF) (hG := hG))
    (wp_serveMetrics : embed.Etcd.serveMetrics.specNone (GF := GF) (hG := hG))
    (wp_isMemberInitialized : embed.isMemberInitialized.spec (GF := GF) (hG := hG))
    (wp_freelist : embed.parseBackendFreelistType.spec (GF := GF) (hG := hG))
    (wp_retention : embed.parseCompactionRetention.spec (GF := GF) (hG := hG))
    (wp_mapAndToken : embed.Config.PeerURLsMapAndToken.spec (GF := GF) (hG := hG))
    (wp_mapAndTokenDisc : embed.Config.PeerURLsMapAndToken.specDisc (GF := GF) (hG := hG))
    (wp_InferLocalAddr : embed.Config.InferLocalAddr.spec (GF := GF) (hG := hG))
    (wp_IsNewCluster : embed.Config.IsNewCluster.spec (GF := GF) (hG := hG))
    (wp_ElectionTicks : embed.Config.ElectionTicks.spec (GF := GF) (hG := hG))
    (wp_listenPeer : embed.Config.getListenPeerURLs.spec (GF := GF) (hG := hG))
    (wp_listenClient : embed.Config.getListenClientURLs.spec (GF := GF) (hG := hG))
    (wp_advertisePeer : embed.Config.getAdvertisePeerURLs.spec (GF := GF) (hG := hG))
    (wp_advertiseClient : embed.Config.getAdvertiseClientURLs.spec (GF := GF) (hG := hG))
    (wp_metrics : embed.Config.getMetricsURLs.spec (GF := GF) (hG := hG))
    (wp_MemberID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (wp_IDString : types.ID.String.spec (GF := GF) (hG := hG))
    (wp_Empty : transport.SocketOpts.Empty.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG)) :
    embed.StartEtcd.spec (GF := GF) (hG := hG) Ap Ac Er G W := by
  intro _ ec c I T D hverify hvalid hready
  have Hb : threadBound GF ≤ 2 ^ 30 - 1 := ThreadBoundLe.threadBound_le
  wp_start as HI
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply hvalid c $$ [HI] as %c1 HI
  · iframe #; iframe HI
  try wp_auto
  iapply fupd_wp
  imod hready c1 $$ HI with ⟨Hec, Hready, HT⟩
  imodintro
  generalize hd : D c1 = d
  iunfold embed.startReady at Hready
  iNamed Hready
  try wp_auto
  wp_apply chan.wp_make1 (V := Unit) as %stopc %γs ⟨#Hsch, -, Hso⟩
  try wp_auto
  generalize «$r0_ptr» = e
  irename «$r0» => He
  ihave %hne : ⌜e ≠ null⌝ $$ [He]
  · iapply typedPointsto_not_null $$ He
  irename cfg => cfgp
  iStructNamed He
  iapply fupd_wp
  imod embed.loggerPool_init _ Hb $$ Hmu with ⟨Hmu, ⟨%γl, #Hpool⟩⟩
  imodintro
  rw [decide_eq_false Hok.metrics]
  try wp_auto
  have hso : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_SocketOpts (structFieldRef Etcd go!"cfg" e) c1 (DFrac.own 1)
  icases hso.access_strict $$ cfg with ⟨Hso', Hcfg⟩
  wp_apply wp_Empty _ _ _ $$ [Hso'] as Hso'
  · iexact Hso'
  ihave cfg := Hcfg $$ Hso'
  clear hso
  rw [Hok.client.noSocketOpts.1, Hok.client.noSocketOpts.2]
  simp only [Bool.not_false, Bool.and_self, Bool.not_true]
  try wp_auto
  ihave #Hr1 := Hrefs
  iunfold embed.isCfgRefs at Hr1
  iNamed Hr1
  wp_apply wp_listenPeer _ _ _ c1 _ $$ [cfg] as %o1 %s1 ⟨cfg, -, -, -⟩
  · iframe cfg; iframe #
  try wp_auto
  wp_apply wp_Strings _ _ $$ [] as %f1 -
  try wp_auto
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f1]
  isplitr
  · ipureintro; rfl
  iintro %sl1 -
  try wp_auto
  wp_apply wp_Info c1.logger' _ _ $$ []
  · iframe #
  try wp_auto
  ihave %hone := hAp _ $$ Hap
  wp_apply wp_peerListeners _ c1 d.vn d.vx _ Hok.minVersion Hok.maxVersion Hok.client.noCiphers Hok.noAutoTLS Hok.noPeerTLS
    Hok.client.noSocketOpts Hok.bindPeers $$ [cfg Hap] as %peers %perr ⟨cfg, Hpl⟩
  · iframe cfg Hap; iframe #
  try wp_auto
  icases Hpl with (⟨%hn, Hpl⟩ | ⟨%hn, #Hpe⟩)
  rotate_left
  · subst hn
    ihave %hpn := errReadable_ne _ $$ Hpe
    cases perr with
    | nil => exact absurd rfl hpn
    | ok ei => ?_
    try wp_auto
    iapply fupd_wp
    imod embed.isStopc_init stopc γs $$ [$Hsch $Hso] with ⟨-, Hstopc⟩
    imodintro
    have hfail := wp_deferFail e_ptr err_ptr serving_ptr e _ (embed.peerVersions c1 d.vn d.vx) d.us d.u hverify hne hpn
    unfold embed.startDefer at hfail
    wp_apply hfail $$ [e err serving Peers Clients sctxs metricsListeners tracingExporterShutdown Server cfg closeOnce stopc errc Hmu Hstopc] as ⟨e, err⟩
    · iframe e err serving
      unfold embed.ownEtcdEarly
      simp only [named]
      rw [embed.isCfgRefs_peerVersions]
      iframe cfg closeOnce Server errc metricsListeners tracingExporterShutdown
      simp only [embed.peerVersions]
      iframe Hmu; iframe #
      isplitl [stopc Hstopc]
      · iexists stopc, γs; iframe
      isplitl [Peers]
      · iexists 0, slice.nil; iframe Peers; iapply embed.ownPeerListeners_nil
      isplitl [Clients]
      · iexists slice.nil, []; iframe Clients
        isplitl []
        · iapply ownSlice_nil
        iapply BigSepL.bigSepL_nil.2; iempintro
      iexists null; iframe sctxs
      unfold embed.ownSctxs
      ileft; ipureintro; rfl
    try wp_auto
    iapply HΦ $$ %null %_ %c1
    iframe Hec HT
    iright
    isplitr
    · ipureintro; exact ⟨rfl, hpn⟩
    ileft; iexact Hpe
  subst hn
  try wp_auto
  wp_apply wp_listenClient _ _ DFrac.discard (embed.peerVersions c1 d.vn d.vx) d.us.listenClient $$ [cfg] as %o2 %s2 ⟨cfg, -, -, -⟩
  · iframe cfg; simp only [embed.peerVersions]; iexact RlistenClient
  try wp_auto
  wp_apply wp_Strings _ _ $$ [] as %f2 -
  try wp_auto
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [f2]
  isplitr
  · ipureintro; rfl
  iintro %sl2 -
  try wp_auto
  wp_apply wp_Info c1.logger' _ _ $$ []
  · iframe #
  try wp_auto
  wp_apply wp_clientListeners _ (embed.peerVersions c1 d.vn d.vx) d.vn d.vx d.u Hok.minVersion Hok.maxVersion (embed.plainClient_peerVersions Hok.client _ _)
    Hok.bindClient $$ [cfg Hac] as %sm %cerr ⟨cfg, Hcl⟩
  · iframe cfg Hac
    simp only [embed.peerVersions]
    rw [← Hok.oneClient]
    iframe #
  try wp_auto
  rw [show embed.clientVersions (embed.peerVersions c1 d.vn d.vx) d.vn d.vx = embed.startedCfg d c1 from rfl]
  icases Hcl with (⟨%hn, Hcl⟩ | ⟨%hn, #Hce⟩)
  rotate_left
  · subst hn
    ihave %hcn := errReadable_ne _ $$ Hce
    cases cerr with
    | nil => exact absurd rfl hcn
    | ok ei => ?_
    try wp_auto
    iapply fupd_wp
    imod embed.isStopc_init stopc γs $$ [$Hsch $Hso] with ⟨-, Hstopc⟩
    imodintro
    have hfail := wp_deferFail e_ptr err_ptr serving_ptr e _ (embed.startedCfg d c1) d.us d.u hverify hne hcn
    unfold embed.startDefer at hfail
    wp_apply hfail $$ [e err serving Peers Hpl Clients sctxs metricsListeners tracingExporterShutdown Server cfg closeOnce stopc errc Hmu Hstopc] as ⟨e, err⟩
    · iframe e err serving
      unfold embed.ownEtcdEarly
      simp only [named]
      rw [embed.isCfgRefs_started]
      iframe cfg closeOnce Server errc metricsListeners tracingExporterShutdown
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iframe Hmu; iframe #
      isplitl [stopc Hstopc]
      · iexists stopc, γs; iframe
      isplitl [Peers Hpl]
      · iexists _, peers; iframe Peers Hpl
      isplitl [Clients]
      · iexists slice.nil, []; iframe Clients
        isplitl []
        · iapply ownSlice_nil
        iapply BigSepL.bigSepL_nil.2; iempintro
      iexists map.nil; iframe sctxs
      unfold embed.ownSctxs
      ileft; ipureintro; rfl
    try wp_auto
    iapply HΦ $$ %null %_ %c1
    iframe Hec HT
    iright
    isplitr
    · ipureintro; exact ⟨rfl, hcn⟩
    ileft; iexact Hce
  subst hn
  icases Hcl with ⟨%sc, Hsm, Hsc⟩
  icases embed.ownServeCtx_lis _ _ _ _ $$ Hsc with ⟨Hsc, ⟨%l, #Hscl, #Hlc⟩⟩
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply embed.range_single iprop(e_ptr ↦ e ∗ (structFieldRef Etcd go!"Clients" e) ↦ slice.nil ∗ sctx_ptr ↦ null ∗ (structFieldRef serveCtx go!"l" sc) ↦□ l)
    iprop(e_ptr ↦ e ∗ ∃ clients : GoSlice, (structFieldRef Etcd go!"Clients" e) ↦ clients ∗ clients ↦* [l]) $$ [-]
  rotate_left
  · iframe Hsm e sctx Clients Hscl
    iintro ⟨Hsm, e, ⟨%clients, Clients, Hcls⟩⟩
    ihave %hclen := ownSlice_len _ _ _ $$ Hcls
    try wp_auto
    wp_apply wp_isMemberInitialized _ (DFrac.own 1) (embed.startedCfg d c1) (fun rb => embed.serverOkSrc d c1 Er G rb true) (embed.serverOkSrc d c1 Er G true false)
      Hok.walDir $$ [cfg Hmu Hask] as %mi ⟨cfg, Hmu, Hask⟩
    · iframe cfg
      unfold embed.serverAskSrc
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iframe Hmu Hask
    try wp_auto
    wp_join iprop(∃ (cluster : Loc) (rb : Bool), ⌜mi = true → rb = true⌝ ∗ memberInitialized_ptr ↦ mi ∗ urlsmap_ptr ↦ cluster ∗
        token_ptr ↦ (if !mi then embed.srcToken d c1 else go!"") ∗ err_ptr ↦ GoInterface.nil ∗ e_ptr ↦ e ∗
        cfg_ptr ↦ (structFieldRef Etcd go!"cfg" e) ∗ (structFieldRef Etcd go!"cfg" e) ↦ embed.startedCfg d c1 ∗
        embed.isInitialCluster (!mi) d.es cluster ∗ embed.serverOkSrc d c1 Er G rb (!mi)) at next with [memberInitialized urlsmap token err e cfgp cfg Hask]
    · cases mi
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        icases Hask with ⟨%rb, Hask⟩
        iapply wp_fupd
        wp_auto
        have hsrc := Hok.source
        unfold embed.clusterSrc at hsrc
        unfold embed.srcToken
        cases heq : d.us.endpoints with
        | nil =>
          rw [heq] at hsrc
          obtain ⟨h1, h2, h3, h4⟩ := hsrc
          wp_apply wp_mapAndToken _ (DFrac.own 1) (embed.startedCfg d c1) _ d.es h1 Hok.noDNS h2 h3 h4
            $$ [cfg] as %mp %M ⟨cfg, Hmp⟩
          · iframe cfg
            try iPkgInit
          try wp_auto
          imod embed.isInitialCluster_intro d.es mp M $$ Hmp with #Hic
          imodintro
          wp_join_done
          iexists mp, rb
          iframe Hic Hask
          iframe
          ipureintro; intro h; cases h
        | cons ep0 eps' =>
          rw [heq] at hsrc
          obtain ⟨h1, h2, h3, h4⟩ := hsrc
          wp_apply wp_mapAndTokenDisc _ (DFrac.own 1) (embed.startedCfg d c1) _ h1 $$ [cfg] as %mp ⟨cfg, Hmp⟩
          · iframe cfg
            try iPkgInit
          try wp_auto
          ihave Hic := embed.isInitialCluster_own c1.Name' d.us.advertisePeer h3 h4 c1.AdvertisePeerUrls' mp $$ [Hmp]
          · iframe Hmp
            iunfold embed.isCfgRefs at Hrefs
            icases Hrefs with ⟨-, -, -, #Hapu, -⟩
            iexact Hapu
          imod Hic with #Hic
          rw [← h2]
          imodintro
          wp_join_done
          iexists mp, rb
          iframe Hic Hask
          iframe
          ipureintro; intro h; cases h
      · simp only [Bool.not_true, ↓reduceIte]
        wp_auto
        wp_join_done
        iexists null, true
        iframe Hask memberInitialized err e cfgp cfg
        isplitr
        · ipureintro; intro; rfl
        isplitl [urlsmap]
        · iexact urlsmap
        isplitl [token]
        · simp only [Bool.false_eq_true, ↓reduceIte]; iexact token
        unfold embed.isInitialCluster
        rw [ite_eq_right (by decide)]
        ipureintro; rfl
    iintro ⟨%cluster, %rb, %hrb, memberInitialized, urlsmap, token, err, e, cfgp, cfg, #Hic, Hask⟩
    try wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hrl
    have hrl : decide (W64 (c1.AutoCompactionRetention'.length : Int) = W64 0) = false := by
      have h1 : c1.AutoCompactionRetention'.length ≠ 0 := fun h => Hok.hasRetention (List.length_eq_zero_iff.1 h)
      apply decide_eq_false
      intro h
      word
    try wp_auto
    try rw [hrl]
    try wp_auto
    wp_apply wp_retention _ _ d.ret Hok.retention $$ []
    · ihave #He := _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit_of_isPkgInit $$ Hpkg
      iunfold _root_.Perennial.go_etcd_io.etcd.server.v3.embed.embedInit at He
      unfold embed.varsInit
      iexact He
    try wp_auto
    wp_apply wp_freelist _ $$ []
    try wp_auto
    wp_apply wp_IsNewCluster _ _ (embed.startedCfg d c1) $$ [cfg] as cfg
    · iexact cfg
    try wp_auto
    wp_apply wp_ElectionTicks _ _ (embed.startedCfg d c1) Hok.tick $$ [cfg] as cfg
    · iexact cfg
    try wp_auto
    wp_apply wp_InferLocalAddr _ d.g _ (embed.startedCfg d c1) d.K d.E Hok.gate Hok.noLocalAddr.1 Hok.noLocalAddr.2 $$ [cfg] as cfg
    · iframe cfg; iframe #
      try iPkgInit
    try wp_auto
    simp only [Hok.noTracing]
    try wp_auto
    have hsv : ({ embed.serverCfgSrc d c1 (!mi) cluster with EnableDistributedTracing' := false } : go_etcd_io.etcd.server.v3.config.ServerConfig) =
        embed.serverCfgSrc d c1 (!mi) cluster := by
      rw [← Hok.noTracing]; rfl
    wp_bind (App (App (App (App _ (Val #c1.logger')) _) _) _)
    iapply wp_print c1.logger' _ _ mi (!mi) d.us d.es d.g d.K d.E ?_ ?_ ?_ Hok.gateLen Hok.clusterFits Hok.endpointsLen $$ []
    · rfl
    · exact Hok.dirLen
    · exact Hok.gate
    · simp only [embed.isCfgRefs_started]
      iframe Hpkg Hlg Hrefs Hgate Hic
    inext
    iintro -
    ihave srvcfg : srvcfg_ptr ↦ embed.serverCfgSrc d c1 (!mi) cluster $$ [srvcfg]
    · iapply ptsto_of_eq _ _ _ ?_ $$ srvcfg
      rw [← hsv]
      with_unfolding_all rfl
    -- the server
    iunfold embed.serverOkSrc at Hask
    ihave Hns := Hask $$ Hic
    ihave %hpl : ⌜sint.Z peers.len = d.us.listenPeer.length ∧ d.us.listenPeer.length < 2 ^ 30⌝ $$ [Hpl]
    · iunfold embed.ownPeerListeners at Hpl
      icases Hpl with ⟨%ps, Hps, %hps, -⟩
      ihave %h := ownSlice_len _ _ _ $$ Hps
      ipureintro
      have h1 := h.1; have h2 := h.2
      exact ⟨by rw [← hps]; word, Hok.fewPeers⟩
    have hsz : GMap.size ({[d.u.Host' := sc]} : GMap GoString Loc) = 1 := embed.size_single _ _
    ihave %hcl : ⌜sint.Z clients.len = 1⌝ $$ [Hcls]
    · ihave %h := ownSlice_len _ _ _ $$ Hcls
      ipureintro
      have h1 := h.1; have h2 := h.2
      simp only [List.length_singleton] at h1
      word
    have hcap : sint.Z (embed.errcCap peers clients ({[d.u.Host' := sc]} : GMap GoString Loc)) = d.us.listenPeer.length + 3 := by
      unfold embed.errcCap
      rw [hsz]
      have h1 := hpl.1; have h2 := hpl.2
      word
    have hsrv := fun rest Φ hrest => wp_startServer Er G U rb mi (embed.serverCfgSrc d c1 (!mi) cluster) e_ptr err_ptr memberInitialized_ptr srvcfg_ptr e rest
      peers clients sm {[d.u.Host' := sc]} γl Φ hrb hEr (by rw [hcap]; have h2 := hpl.2; omega) hrest hStart
    unfold embed.startServer at hsrv
    wp_pure
    wp_pure
    wp_pure
    wp_pure
    wp_bind (App (App (Val exceptionSeq) _) _)
    iapply hsrv _ _ ?_ $$ [Hns e err memberInitialized srvcfg Peers Clients sctxs Hsm Server errc]
    · intro v; rfl
    · iframe e memberInitialized srvcfg Hns
      isplitr
      · iPkgInit
      isplitr
      · simp only [embed.serverCfgSrc, embed.serverCfg, embed.srvCfgOf, embed.startedCfg, embed.clientVersions, embed.peerVersions]
        iexact Hfg
      isplitl [err]
      · iexists _; iexact err
      unfold embed.ownNewEtcd
      simp only [named]
      iframe Peers Clients sctxs Hsm Server errc
    isplit
    · -- `NewServer` failed
      iintro %serr ⟨Her, -, e, err, -, -, Hown⟩
      ihave %hsn := hEr serr $$ Her
      iunfold embed.ownNewEtcd at Hown
      icases Hown with ⟨Peers, Clients, sctxs, Hsm, Server, errc⟩
      simp only [named]
      try wp_auto
      iapply fupd_wp
      imod embed.isStopc_init stopc γs $$ [$Hsch $Hso] with ⟨-, Hstopc⟩
      imodintro
      have hfail := wp_deferFail e_ptr err_ptr serving_ptr e serr (embed.startedCfg d c1) d.us d.u hverify hne hsn
      unfold embed.startDefer at hfail
      wp_apply hfail $$ [e err serving Peers Hpl Clients Hcls sctxs Hsm Hsc metricsListeners tracingExporterShutdown Server cfg closeOnce stopc errc Hmu Hstopc]
        as ⟨e, err⟩
      · iframe e err serving
        unfold embed.ownEtcdEarly
        simp only [named]
        rw [embed.isCfgRefs_started]
        iframe cfg closeOnce Server errc metricsListeners tracingExporterShutdown
        simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
        iframe Hmu; iframe #
        isplitl [stopc Hstopc]
        · iexists stopc, γs; iframe
        isplitl [Peers Hpl]
        · iexists _, peers; iframe Peers Hpl
        isplitl [Clients Hcls]
        · iexists clients; iframe Clients Hcls
        iexists sm; iframe sctxs
        unfold embed.ownSctxs
        iright; iexists sc; iframe Hsm Hsc
      try wp_auto
      iapply HΦ $$ %null %_ %c1
      iframe Hec HT
      iright
      isplitr
      · ipureintro; exact ⟨rfl, hsn⟩
      iright; iexact Her
    iintro %srv %errc1 %γ ⟨%hγ, HU, #Herrc, Hsend, e, err, memberInitialized, srvcfg, Hown⟩
    iunfold embed.ownNewEtcd at Hown
    icases Hown with ⟨Peers, Clients, sctxs, Hsm, Server, errc⟩
    simp only [named]
    ipersist Server
    ipersist sctxs
    ipersist Peers
    ipersist Hsm
    iapply fupd_wp
    imod embed.isStopc_init stopc γs $$ [$Hsch $Hso] with ⟨#Hstopc, -⟩
    ihave ⟨HU, #Hstg⟩ := hU srv $$ HU
    imod embed.etcdShared_init e errc1 srv (embed.startedCfg d c1) γ (by omega) $$ [cfg stopc errc Hsend wg] with ⟨#Hshared, Hh⟩
    · rw [hγ]
      iframe cfg errc Hsend wg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iframe #
      iframe stopc
    imodintro
    ihave #Hrun : embed.etcdRunning e (embed.startedCfg d c1) d.us γ srv $$ []
    · unfold embed.etcdRunning
      simp only [named]
      rw [embed.isCfgRefs_started]
      iframe #
    wp_auto
    rw [hone]
    wp_apply wp_servePeers e (embed.startedCfg d c1) d.us γ srv peers $$ [Hh Hpl HU] as ⟨Hh, HV⟩
    · iframe Hh Hpl HU; iframe #
    try wp_auto
    wp_apply wp_serveClients e (embed.startedCfg d c1) d.us γ srv sm sc d.u ⟨Hok.clients.1, Hok.clients.2, Hok.clients.3, Hok.clients.4⟩ $$ [Hh Hsc HV] as ⟨Hh, HW⟩
    · iframe Hh HV
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iframe Hsc; iframe #
    try wp_auto
    ihave #Hsh := Hshared
    iunfold embed.etcdShared at Hsh
    icases Hsh with ⟨#Hcfg, -⟩
    simp only [named]
    wp_apply wp_serveMetrics e DFrac.discard (embed.startedCfg d c1) Hok.noMetrics $$ [] as -
    · iexact Hcfg
    try wp_auto
    ihave ⟨HW, %mid, #Hmid⟩ := hW srv $$ HW
    wp_apply wp_MemberID srv mid $$ []
    · iframe Hmid
    try wp_auto
    wp_apply wp_IDString mid $$ [] as %ids -
    try wp_auto
    wp_apply wp_String _ _ $$ [] as %fg0 -
    try wp_auto
    wp_apply wp_advertisePeer _ DFrac.discard _ (embed.startedCfg d c1) _ $$ [] as %og1 %sg1 -
    · iframe Hcfg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iexact RadvertisePeer
    try wp_auto
    wp_apply wp_Strings _ _ $$ [] as %fg1 -
    try wp_auto
    wp_apply wp_listenPeer _ DFrac.discard _ (embed.startedCfg d c1) _ $$ [] as %og2 %sg2 -
    · iframe Hcfg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iexact RlistenPeer
    try wp_auto
    wp_apply wp_Strings _ _ $$ [] as %fg2 -
    try wp_auto
    wp_apply wp_advertiseClient _ DFrac.discard _ (embed.startedCfg d c1) _ $$ [] as %og3 %sg3 -
    · iframe Hcfg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iexact RadvertiseClient
    try wp_auto
    wp_apply wp_Strings _ _ $$ [] as %fg3 -
    try wp_auto
    wp_apply wp_listenClient _ DFrac.discard _ (embed.startedCfg d c1) _ $$ [] as %og4 %sg4 -
    · iframe Hcfg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iexact RlistenClient
    try wp_auto
    wp_apply wp_Strings _ _ $$ [] as %fg4 -
    try wp_auto
    wp_apply wp_metrics _ DFrac.discard _ (embed.startedCfg d c1) _ $$ [] as %og5 %sg5 -
    · iframe Hcfg
      simp only [embed.startedCfg, embed.clientVersions, embed.peerVersions]
      iexact RlistenMetrics
    try wp_auto
    wp_apply wp_Strings _ _ $$ [] as %fg5 -
    try wp_auto
    wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [fg0, fg1, fg2, fg3, fg4, fg5]
    isplitr
    · ipureintro; rfl
    iintro %slg -
    try wp_auto
    wp_apply wp_Info c1.logger' _ _ $$ []
    · iframe #
    try wp_auto
    have hok := wp_deferOk e_ptr err_ptr serving_ptr e
    unfold embed.startDefer at hok
    wp_apply hok $$ [$e $err] as ⟨e, err⟩
    try wp_auto
    iapply HΦ $$ %e %_ %c1
    iframe Hec HT
    ileft
    isplitr
    · ipureintro; rfl
    iexists srv
    iframe HW
    rw [hd]
    unfold embed.etcdStarted
    iexists γ
    iframe Hh Hrun
  iintro ⟨e, Clients, sctx, #Hscl⟩
  wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [l]
  isplitr
  · ipureintro; rfl
  iintro %sl3 ⟨Hsl3, -⟩
  try wp_auto
  wp_apply wp_slice_append (V := GoInterface) slice.nil [] _ [l] _ $$ [$Hsl3] as %cl3 ⟨Hcl3, -, -⟩
  · isplitl []
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  try wp_auto
  isplitr
  · ipureintro; rfl
  iframe e
  iexists cl3
  iframe Clients
  rw [List.nil_append]
  iexact Hcl3

end proof

end EtcdGrove
end Perennial
