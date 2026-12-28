/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/Server.lean` (item 4, the server
start). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Server
public import Spec.google_golang_org.grpc.CustomCodec
public import Spec.google_golang_org.grpc.StatsHandler
public import Spec.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.NewServerHandler
public import Spec.google_golang_org.grpc.ChainUnaryInterceptor
public import Spec.google_golang_org.grpc.ChainStreamInterceptor
public import Spec.google_golang_org.grpc.MaxRecvMsgSize
public import Spec.google_golang_org.grpc.MaxSendMsgSize
public import Spec.google_golang_org.grpc.MaxConcurrentStreams
public import Spec.google_golang_org.grpc.WaitForHandlers
public import Spec.google_golang_org.grpc.NewServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.getServerMetrics
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newLogUnaryInterceptor
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__UnaryServerInterceptor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newUnaryInterceptor
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__StreamServerInterceptor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newStreamInterceptor
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__MaxRequestBytesWithOverhead
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StopServing
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewQuotaKVServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterKVServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewWatchServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterWatchServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewQuotaLeaseServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterLeaseServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewClusterServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterClusterServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewAuthServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterAuthServer
public import Spec.google_golang_org.grpc.health.NewServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newHealthNotifier
public import Spec.google_golang_org.grpc.health.grpc_health_v1.RegisterHealthServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NewMaintenanceServer
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RegisterMaintenanceServer
public import Spec.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ServerMetrics__InitializeMetrics
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqPoolLend
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- `Forall₂` of appended lists. -/
theorem v3rpc.srvOpts_forall2_app {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {m1 m2 : List β}, List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 →
      List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons a h1, h => .cons a (v3rpc.srvOpts_forall2_app h1 h)

/-- Options that add no interceptor, each of some kind. -/
theorem v3rpc.srvOpts_quiet (optOk : GoInterface → IProp GF)
    (hopt : ∀ v, optOk v ⊢ ∃ k : SrvOptKind, ⌜k.unary = [] ∧ k.stream = []⌝ ∗ grpcSrvOpt v k) (vs : List GoInterface) :
    ([∗list] v ∈ vs, optOk v) ⊢
      ∃ ks : List SrvOptKind, ⌜srvOptsUnary ks = [] ∧ srvOptsStream ks = []⌝ ∗ [∗list] v;k ∈ vs;ks, grpcSrvOpt v k := by
  induction vs with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  | cons v vs ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hv, H⟩
    icases hopt v $$ Hv with ⟨%k, %hk, Hv⟩
    icases ih $$ H with ⟨%ks, %hks, H⟩
    iexists k :: ks
    isplitr
    · ipureintro
      simp only [srvOptsUnary, srvOptsStream, List.flatMap_cons] at hks ⊢
      rw [hk.1, hk.2, hks.1, hks.2]
      exact ⟨rfl, rfl⟩
    iapply BigSepL2.bigSepL2_cons.2
    iframe

/-- A neutral option is one. -/
theorem v3rpc.srvOpt_neutral (v : GoInterface) :
    grpcSrvOpt (GF := GF) v .neutral ⊢ ∃ k : SrvOptKind, ⌜k.unary = [] ∧ k.stream = []⌝ ∗ grpcSrvOpt v k := by
  iintro H
  iexists .neutral
  iframe H
  ipureintro; exact ⟨rfl, rfl⟩

theorem v3rpc.srvOptsUnary_append (a b : List SrvOptKind) :
    srvOptsUnary (a ++ b) = srvOptsUnary a ++ srvOptsUnary b := by
  simp [srvOptsUnary, List.flatMap_append]

theorem v3rpc.srvOptsStream_append (a b : List SrvOptKind) :
    srvOptsStream (a ++ b) = srvOptsStream a ++ srvOptsStream b := by
  simp [srvOptsStream, List.flatMap_append]

theorem v3rpc.srvOptsUnary_single (k : SrvOptKind) : srvOptsUnary [k] = k.unary := by
  simp [srvOptsUnary]

theorem v3rpc.srvOptsStream_single (k : SrvOptKind) : srvOptsStream [k] = k.stream := by
  simp [srvOptsStream]

/-- A thread token lends its levels 4 and 5. -/
theorem srvLevels_lend45 (HL : srvLevels (GF := GF)) :
    threadTok (GF := GF) ⊢ levelTok 4 ∗ levelTok 5 ∗ (levelTok 4 ∗ levelTok 5 -∗ threadTok) := by
  unfold srvLevels srvLevelK srvRevokeK at HL
  iintro H
  icases (threadTok_level0 (GF := GF)).1 $$ H with ⟨H0, H⟩
  icases (threadTokFrom_succ (GF := GF) 1 (by omega)).1 $$ H with ⟨H1, H⟩
  icases (threadTokFrom_succ (GF := GF) 2 (by omega)).1 $$ H with ⟨H2, H⟩
  icases (threadTokFrom_succ (GF := GF) 3 (by omega)).1 $$ H with ⟨H3, H⟩
  icases (threadTokFrom_succ (GF := GF) 4 (by omega)).1 $$ H with ⟨H4, H⟩
  icases (threadTokFrom_succ (GF := GF) 5 (by omega)).1 $$ H with ⟨H5, H⟩
  iframe H4 H5
  iintro ⟨H4, H5⟩
  iapply (threadTok_level0 (GF := GF)).2
  iframe H0
  iapply (threadTokFrom_succ (GF := GF) 1 (by omega)).2
  iframe H1
  iapply (threadTokFrom_succ (GF := GF) 2 (by omega)).2
  iframe H2
  iapply (threadTokFrom_succ (GF := GF) 3 (by omega)).2
  iframe H3
  iapply (threadTokFrom_succ (GF := GF) 4 (by omega)).2
  iframe H4
  iapply (threadTokFrom_succ (GF := GF) 5 (by omega)).2
  iframe H5 H

set_option maxHeartbeats 0 in
theorem v3rpc.Server.wp_proof (optOk : GoInterface → IProp GF)
    (hopt : ∀ v, optOk v ⊢ ∃ k : SrvOptKind, ⌜k.unary = [] ∧ k.stream = []⌝ ∗ grpcSrvOpt v k)
    (P : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (R : Loc → v3rpc.GrpcCfg GF → Loc → IProp GF)
    (hCodec : grpc.CustomCodec.spec (GF := GF) (hG := hG))
    (hStats : grpc.StatsHandler.spec (GF := GF) (hG := hG))
    (hOtel : otelgrpc.NewServerHandler.spec (GF := GF) (hG := hG))
    (hChainU : grpc.ChainUnaryInterceptor.spec (GF := GF) (hG := hG))
    (hChainS : grpc.ChainStreamInterceptor.spec (GF := GF) (hG := hG))
    (hRecv : grpc.MaxRecvMsgSize.spec (GF := GF) (hG := hG))
    (hSend : grpc.MaxSendMsgSize.spec (GF := GF) (hG := hG))
    (hStreams : grpc.MaxConcurrentStreams.spec (GF := GF) (hG := hG))
    (hWait : grpc.WaitForHandlers.spec (GF := GF) (hG := hG))
    (hNewSrv : grpc.NewServer.spec (GF := GF) (hG := hG))
    (hSS : EtcdServer.StopServing.spec (GF := GF) (hG := hG))
    (hMetrics : v3rpc.getServerMetrics.spec (GF := GF) (hG := hG))
    (hLogIc : v3rpc.newLogUnaryInterceptor.spec (GF := GF) (hG := hG))
    (hPromU : grpc_prometheus.ServerMetrics.UnaryServerInterceptor.spec (GF := GF) (hG := hG))
    (hUIc : v3rpc.newUnaryInterceptor.spec (GF := GF) (hG := hG))
    (hPromS : grpc_prometheus.ServerMetrics.StreamServerInterceptor.spec (GF := GF) (hG := hG))
    (hSIc : v3rpc.newStreamInterceptor.spec (GF := GF) (hG := hG))
    (hMRB : config.ServerConfig.MaxRequestBytesWithOverhead.spec (GF := GF) (hG := hG))
    (hNewKV : v3rpc.NewQuotaKVServer.spec (GF := GF) (hG := hG))
    (hRegKV : etcdserverpb.RegisterKVServer.spec (GF := GF) (hG := hG))
    (hNewW : v3rpc.NewWatchServer.spec (GF := GF) (hG := hG))
    (hRegW : etcdserverpb.RegisterWatchServer.spec (GF := GF) (hG := hG))
    (hNewL : v3rpc.NewQuotaLeaseServer.spec (GF := GF) (hG := hG))
    (hRegL : etcdserverpb.RegisterLeaseServer.spec (GF := GF) (hG := hG))
    (hNewC : v3rpc.NewClusterServer.spec (GF := GF) (hG := hG))
    (hRegC : etcdserverpb.RegisterClusterServer.spec (GF := GF) (hG := hG))
    (hNewA : v3rpc.NewAuthServer.spec (GF := GF) (hG := hG))
    (hRegA : etcdserverpb.RegisterAuthServer.spec (GF := GF) (hG := hG))
    (hHealth : health.NewServer.spec (GF := GF) (hG := hG))
    (hNotif : v3rpc.newHealthNotifier.spec (GF := GF) (hG := hG))
    (hRegH : grpc_health_v1.RegisterHealthServer.spec (GF := GF) (hG := hG))
    (hNewM : v3rpc.Server.constructMaintenance P R)
    (hRegM : etcdserverpb.RegisterMaintenanceServer.spec (GF := GF) (hG := hG))
    (hInit : grpc_prometheus.ServerMetrics.InitializeMetrics.spec (GF := GF) (hG := hG)) :
    v3rpc.Server.withMaintenanceOpts optOk P R := by
  intro _
  intro s C d gsl gvs Htb30
  wp_start as ⟨⟨HM, #Hc⟩, #Hsvs, Hlr, Hbr, Hgo, #Hd, %Hdb, #Hgvs, Hgn⟩
  iunfold srvServes at Hsvs
  icases Hsvs with ⟨%HLv, #Hvp⟩
  iunfold v3rpc.grpcCfgOk at Hc
  icases Hc with ⟨#HKV, #Hws, #Hkv, #Hids, #Hlg0, #Hlg0n, #Hlg, #Hlgn, #Hqb, #Hmid, #Hn, %Hmx, #Hwd,
    #Hlead, #Hcl, #Hrc, #Hlk, #Hch, #Hstop, #Htm, #Het, #Hm, #Hfg, #Hgate, #Hmt, #Htr, #Htsl,
    #Htos, #Hoo, #Hprov, #Hmcs, #Hmvcc, #Htracing⟩
  ihave #Hlg0o := zapLoggerOk_orNil _ $$ Hlg0n
  -- the six `ServiceDesc`s: `v3rpc`'s package fact (item 8)
  ihave #Hdescs : (v3rpc.svcDescsOk : IProp GF) $$ []
  · ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc $$ []
    · iPkgInit
    ihave Hvi : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Pv
    icases Hvi with ⟨-, -, -, -, -, -, #H, -⟩
    iexact H
  ihave #Psrv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Pst : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage $$ []
  · iPkgInit
  wp_auto
  wp_alloc cp as Hcp
  (try wp_auto)
  wp_apply (hCodec _) as %o1 #Ho1
  · ipureintro; exact v3rpc.codec_proto cp
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o1])
  isplitr
  · ipureintro; rfl
  iintro %l1 ⟨Hl1, -⟩
  (try wp_auto)
  ihave Hn0 := ownSlice_nil (V := GoInterface) (GF := GF) DFrac.discard
  ihave Hc0 := ownSliceCap_nil (V := GoInterface) (GF := GF)
  wp_apply (wp_slice_append_persistent (V := GoInterface) slice.nil [] _ [o1] (DFrac.own 1))
    $$ [Hn0 Hc0 Hl1] as %o_1 ⟨#Ho_1, Hcap1, -⟩
  · iframe #; iframe
  (try wp_auto)
  wp_apply (hMetrics C.mt C.lg0) as %pm #Hpm
  · iframe #
  (try wp_auto)
  wp_apply (hLogIc s C.lg C.wd) as %il ⟨#Hil, #HilNR, #Hilid⟩
  · iframe #
  (try wp_auto)
  wp_apply (hPromU pm) as %im ⟨#Him, #HimNR, %Himid⟩
  · iframe #
  (try wp_auto)
  haveI : ThreadBoundLe GF (2 ^ 30) := ⟨Htb30⟩
  wp_apply (hUIc s C.c C.mid) as %iu ⟨#Hiu, #HiuNR, #Hiuid⟩
  · iframe #
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) (l := [il, im, iu])
  isplitr
  · ipureintro; rfl
  iintro %lu ⟨Hlu, -⟩
  ipersist Hlu
  (try wp_auto)
  wp_apply (hPromS pm) as %ims #Hims
  · iframe #
  (try wp_auto)
  wp_apply (hSIc s C.c C.ch C.mid C.tm C.et) $$ [Hgo Hlr] as %is ⟨#His, Hgo, Hlr⟩
  · iframe; iframe #
    ipureintro; exact Htb30
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoFunc) (l := [ims, is])
  isplitr
  · ipureintro; rfl
  iintro %ls ⟨Hls, -⟩
  ipersist Hls
  (try wp_auto)
  generalize C.tr = tr
  wp_join iprop(s_ptr ↦ s ∗ ∃ (o2 : GoSlice) (vs2 : List GoInterface) (ks2 : List SrvOptKind),
      opts_ptr ↦ o2 ∗ o2 ↦*□ vs2 ∗ ownSliceCap GoInterface o2 (DFrac.own 1) ∗
      ([∗list] v;k ∈ vs2;ks2, grpcSrvOpt v k) ∗ ⌜srvOptsUnary ks2 = [] ∧ srvOptsStream ks2 = []⌝)
      with [s opts Hcap1] as ⟨s, %o2, %vs2, %ks2, opts, #Ho2, Hcap2, #Hvs2, %Hks2⟩
  · (try wp_auto)
    iframe s
    iexists o_1, ([] ++ [o1]), [SrvOptKind.neutral]
    iframe; iframe #
    isplitl []
    · simp only [List.nil_append]
      iapply BigSepL2.bigSepL2_singleton.2; iexact Ho1
    · ipureintro; exact ⟨rfl, rfl⟩
  · (try wp_auto)
    -- (#94 pin32 G2) tracing on: one option sets the provider
    icases Hprov with (%Hoff | #Hprov)
    · exfalso; simp_all
    wp_apply (hOtel C.tsl C.tos) as %h ⟨%hl, %Hhl, #Hh⟩
    · iframe #
    subst Hhl
    (try wp_auto)
    wp_apply (hStats _) as %o3 #Ho3
    · iexact Hh
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoInterface) (l := [o3])
    isplitr
    · ipureintro; rfl
    iintro %l3 ⟨Hl3, -⟩
    (try wp_auto)
    wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o3] (DFrac.own 1))
      $$ [Hcap1 Hl3] as %o_3 ⟨#Ho_3, Hcap3, -⟩
    · iframe; iframe #
    (try wp_auto)
    isplitl []
    · ipureintro; rfl
    iframe s
    iexists o_3, (([] ++ [o1]) ++ [o3]), [SrvOptKind.neutral, SrvOptKind.stats (interface.mkOk (go.GoType.PointerType go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.ty) #hl)]
    iframe; iframe #
    isplitl []
    · simp only [List.nil_append, List.singleton_append]
      iapply BigSepL2.bigSepL2_cons.2
      isplitl []
      · iexact Ho1
      · iapply BigSepL2.bigSepL2_singleton.2; iexact Ho3
    · ipureintro; exact ⟨rfl, rfl⟩
  (try wp_auto)
  wp_apply (hChainU _ [il, im, iu]) as %o4 #Ho4
  · iframe #
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o4])
  isplitr
  · ipureintro; rfl
  iintro %l4 ⟨Hl4, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o4] (DFrac.own 1))
    $$ [Hcap2 Hl4] as %o_4 ⟨#Ho_4, Hcap4, -⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hChainS _ [ims, is]) as %o5 #Ho5
  · iframe #
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o5])
  isplitr
  · ipureintro; rfl
  iintro %l5 ⟨Hl5, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o5] (DFrac.own 1))
    $$ [Hcap4 Hl5] as %o_5 ⟨#Ho_5, Hcap5, -⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hMRB (srvCfgAddr s) C.m)
  · iframe #
  (try wp_auto)
  wp_apply (hRecv _) as %o6 #Ho6
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o6])
  isplitr
  · ipureintro; rfl
  iintro %l6 ⟨Hl6, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o6] (DFrac.own 1))
    $$ [Hcap5 Hl6] as %o_6 ⟨#Ho_6, Hcap6, -⟩
  · iframe; iframe #
  (try wp_auto)
  (try simp only [v3rpc.maxSendBytes])
  (try wp_auto)
  wp_apply (hSend _) as %o7 #Ho7
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o7])
  isplitr
  · ipureintro; rfl
  iintro %l7 ⟨Hl7, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o7] (DFrac.own 1))
    $$ [Hcap6 Hl7] as %o_7 ⟨#Ho_7, Hcap7, -⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hStreams _) as %o8 #Ho8
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o8])
  isplitr
  · ipureintro; rfl
  iintro %l8 ⟨Hl8, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o8] (DFrac.own 1))
    $$ [Hcap7 Hl8] as %o_8 ⟨#Ho_8, Hcap8, -⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (hWait _) as %o9 #Ho9
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) (l := [o9])
  isplitr
  · ipureintro; rfl
  iintro %l9 ⟨Hl9, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o9] (DFrac.own 1))
    $$ [Hcap8 Hl9] as %o_9 ⟨#Ho_9, Hcap9, -⟩
  · iframe; iframe #
  (try wp_auto)
  -- the slot of `wgMu` that `StopServing` takes, from the pool of a server that never stops
  iunfold srvVerPool at Hvp
  icases Hvp with ⟨%γv, %γg, #Hnv, #Hvp⟩
  iunfold srvGoRes at Hgo
  icases Hgo with ⟨Hwg0, Htok⟩
  icases srvLevels_lend45 HLv $$ Htok with ⟨Ht4, Ht5, Htok⟩
  iapply fupd_wp
  imod threadPool.borrowL srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hvp $Ht4] with ⟨HJ, Hlv⟩
  icases HJ with ⟨Hbn, Hwg⟩
  imodintro
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ gsl gvs DFrac.discard)
    $$ [Hcap9] as %oF ⟨#HoF, -, -⟩
  · iframe; iframe #
  (try wp_auto)
  icases v3rpc.srvOpts_quiet optOk hopt gvs $$ Hgn with ⟨%gks, %hgks, #Hgn'⟩
  ihave #Pgrpc : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc $$ []
  · iPkgInit
  wp_apply (hNewSrv _ _ (((((((ks2 ++ [SrvOptKind.chainUnary [il, im, iu]]) ++
      [SrvOptKind.chainStream [ims, is]]) ++ [SrvOptKind.neutral]) ++ [SrvOptKind.neutral]) ++
      [SrvOptKind.neutral]) ++ [SrvOptKind.neutral]) ++ gks)) as %gs Hgs
  · iframe #
    iframe Hgn'
    repeat isplitl []
    all_goals (iapply BigSepL2.bigSepL2_nil.2; iempintro)
  simp only [v3rpc.srvOptsUnary_append, v3rpc.srvOptsStream_append, v3rpc.srvOptsUnary_single,
    v3rpc.srvOptsStream_single, hgks.1, hgks.2,
    SrvOptKind.unary, SrvOptKind.stream, List.nil_append, List.append_nil, Hks2.1, Hks2.2]
  (try wp_auto)
  -- `s.StopServing(grpcServer.Stop)`: never run
  wp_apply (hSS s γg _ (goNeverStops γg)) $$ [Hwg Ht5] as ⟨Hwg, Ht5⟩
  · iframe Hwg Ht5 Hnv
    iintro !> %Φ' ⟨#Hn, #Hs⟩ -
    iexfalso
    iapply goStopped_never γg $$ [Hn Hs]
    iframe #
  iapply fupd_wp
  imod etcdhttp.giveBackL_later srvVerN 4 γv _ ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hvp $Hlv Hbn Hwg] with Ht4
  · inext; iframe Hbn Hwg
  imodintro
  ihave Htok := Htok $$ [Ht4 Ht5]
  · iframe Ht4 Ht5
  ihave Hgo : srvGoRes s $$ [Hwg0 Htok]
  · iunfold srvGoRes; iframe Hwg0 Htok
  (try wp_auto)
  iunfold v3rpc.svcDescsOk at Hdescs
  icases Hdescs with ⟨⟨%kmds, %ksds, #HdKV, %HkvD⟩, ⟨%wsds, #HdW, %HwD⟩, ⟨%lmds, %lsds, #HdL, %HlD⟩,
    ⟨%cmds, %csds, #HdC, %HcD⟩, ⟨%amds, %asds, #HdA, %HaD⟩, ⟨%mmds, %msds, #HdM, %HmD⟩⟩
  ihave #HdKV := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdKV
  ihave #HdW := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdW
  ihave #HdL := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdL
  ihave #HdC := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdC
  ihave #HdA := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdA
  ihave #HdM := v3rpc.pbDescIs_grpc _ _ _ _ _ $$ HdM
  wp_apply (hNewKV s C.A C.n C.lg C.qb Hmx) $$ []
    as %kv ⟨%q, %p, %cid, %mid', %Hkv, #Hq, #Hp⟩
  · iframe; iframe #
  subst Hkv
  (try wp_auto)
  wp_apply (hRegKV gs _ _ _ [] [] [] _ _ kmds ksds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨List.not_mem_nil, ⟨etcdserverpb.KVServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.kvDesc_nodup kmds ksds ⟨HkvD.1, HkvD.2.1⟩, ⟨_, rfl, v3rpc.ServerMethodSets.kv_te⟩,
      HkvD.2.2⟩
    exact v3rpc.ServerMethodSets.kv_impl
  (try wp_auto)
  wp_apply (hNewW s C.E C.tag C.wsl C.lg0 C.m d)
    as %ws ⟨%pw, %lgw, %cidw, %midw, %Hws', #Hpw, #Hmw⟩
  · iframe #; ipureintro; exact Hdb
  subst Hws'
  (try wp_auto)
  wp_apply (hRegW gs _ _ _ _ _ _ _ _ [] wsds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨by decide, ⟨etcdserverpb.WatchServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.watchDesc_nodup wsds HwD.1, ⟨_, rfl, v3rpc.ServerMethodSets.watch_te⟩, ?_⟩
    · exact v3rpc.ServerMethodSets.watch_impl
    · intro sd hsd
      left
      have h := List.mem_map_of_mem (f := (·.ClientStreams')) hsd
      rw [HwD.2] at h
      simpa using h
  (try wp_auto)
  wp_apply (hNewL s C.A C.lg0 C.lg C.qb) $$ [] as %lv ⟨%ql, %lp, %lcid, %lmid, %Hlv, #Hql, #Hlps⟩
  · iframe; iframe #
  subst Hlv
  (try wp_auto)
  wp_apply (hRegL gs _ _ _ _ _ _ _ _ lmds lsds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨by decide, ⟨etcdserverpb.LeaseServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.leaseDesc_nodup lmds lsds ⟨HlD.1, HlD.2.1⟩, ⟨_, rfl, v3rpc.ServerMethodSets.lease_te⟩,
      HlD.2.2⟩
    exact v3rpc.ServerMethodSets.lease_impl
  (try wp_auto)
  wp_apply (hNewC s C.c) as %pc -
  · iframe #
  (try wp_auto)
  wp_apply (hRegC gs _ _ _ _ _ _ _ _ cmds csds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨by decide, ⟨etcdserverpb.ClusterServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.clusterDesc_nodup cmds csds HcD, ⟨_, rfl, v3rpc.ServerMethodSets.cluster_te⟩, ?_⟩
    · exact v3rpc.ServerMethodSets.cluster_impl
    · rw [HcD.2]; intro sd hsd; cases hsd
  (try wp_auto)
  wp_apply (hNewA s) as %pa #Hpa
  (try wp_auto)
  wp_apply (hRegA gs _ _ _ _ _ _ _ _ amds asds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨by decide, ⟨etcdserverpb.AuthServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.authDesc_nodup amds asds HaD,
      ⟨_, rfl, v3rpc.ServerMethodSets.auth_te⟩, ?_⟩
    · exact v3rpc.ServerMethodSets.auth_impl
    · intro sd hsd
      rw [List.map_eq_nil_iff.mp HaD.2] at hsd
      cases hsd
  (try wp_auto)
  ihave #Phv1 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.health.grpc_health_v1 $$ []
  · iPkgInit
  wp_apply hHealth as %hs ⟨%Hhs, #Hhsrv⟩
  (try wp_auto)
  wp_apply (hNotif hs s C.lg C.fg) $$ [Hlr] as %hn ⟨Hlr, #Hnotifier⟩
  · iframe; iframe #; ipureintro; exact Hhs
  (try wp_auto)
  wp_apply (hRegH gs hs) $$ [Hgs] as ⟨%rs, %srs, Hgs, %Hrs1, %Hrs2⟩
  · iframe; iframe #; ipureintro; decide
  (try wp_auto)
  wp_apply (hNewM s C hn) $$ [HM] as %mv ⟨%pmt, %Hmv, HM⟩
  · iframe HM; iframe #
  subst mv
  (try wp_auto)
  wp_apply (hRegM gs _ _ _ _ _ _ _ _ mmds msds) $$ [Hgs] as Hgs
  · iframe; iframe #
    ipureintro
    refine ⟨by decide, ⟨etcdserverpb.MaintenanceServer.ty, ⟨_, _⟩, rfl, rfl, ?_⟩,
      v3rpc.maintDesc_nodup mmds msds ⟨HmD.1, HmD.2.1⟩, ⟨_, rfl, v3rpc.ServerMethodSets.maint_te⟩,
      HmD.2.2⟩
    exact v3rpc.ServerMethodSets.maint_impl
  (try wp_auto)
  wp_apply (hInit pm gs) $$ [Hgs] as Hgs
  · iframe; iframe #
  (try wp_auto)
  -- (2026-11-24) the chain is etcd's, by identity (what the members' axiom reads)
  ihave #Hics := v3rpc.etcdUnaryIcs_intro s il im iu Himid $$ [Hilid Hiuid]
  · iframe #
  -- the watch server's member id is the configuration's (both the server's `memberID` field)
  ihave %Hmeq := typedPointsto_agree_wand _ _ _ _ _ $$ Hmw Hmid
  iapply HΦ
  iexists q, p, pw, pa, ql, lp, pc, pmt, il, im, iu, ims, is, _, _, _, cid, mid', lcid, lmid,
    ⟨s, C.E, C.wsl, C.tag, cidw, midw, lgw, C.m + W64 (512 * 1024)⟩
  iframe HM Hgs
  isplitr
  · ipureintro
    refine ⟨rs, srs, ?_, ?_, Hrs1, ?_⟩
    · rw [v3rpc.descRegs_funcs _ kmds v3rpc.kvDescFuncs _ HkvD.1,
        v3rpc.descRegs_funcs _ lmds v3rpc.leaseDescFuncs _ HlD.1,
        v3rpc.descRegs_funcs _ cmds v3rpc.clusterDescFuncs _ HcD.1,
        v3rpc.descRegs_funcs _ amds v3rpc.authDescFuncs _ HaD.1,
        v3rpc.descRegs_funcs _ mmds v3rpc.maintDescFuncs _ HmD.1]
      simp only [descRegs, List.map_nil, List.nil_append, List.append_nil, List.append_assoc]
      rfl
    · rw [v3rpc.descSRegs_funcs _ ksds [(go!"RangeStream", functions etcdserverpb._KV_RangeStream_Handler [])] _ HkvD.2.1,
        v3rpc.descSRegs_funcs _ wsds [(go!"Watch", functions etcdserverpb._Watch_Watch_Handler [])] _ HwD.1,
        v3rpc.descSRegs_funcs _ lsds [(go!"LeaseKeepAlive", functions etcdserverpb._Lease_LeaseKeepAlive_Handler [])] _ HlD.2.1,
        v3rpc.descSRegs_funcs _ msds [(go!"Snapshot", functions etcdserverpb._Maintenance_Snapshot_Handler [])] _ HmD.2.1,
        show csds = [] from HcD.2]
      simp only [HaD.2, List.map_eq_nil_iff.mp HaD.2, descSRegs, List.map_nil, List.map_cons,
        List.nil_append, List.append_nil, List.append_assoc]
      rfl
    · exact v3rpc.server_nodup kmds lmds cmds amds mmds ksds wsds lsds csds asds msds _ _ _ _ _ _
        rs srs (v3rpc.kvDesc_nodup kmds ksds ⟨HkvD.1, HkvD.2.1⟩) (v3rpc.watchDesc_nodup wsds HwD.1)
        (v3rpc.leaseDesc_nodup lmds lsds ⟨HlD.1, HlD.2.1⟩) (v3rpc.clusterDesc_nodup cmds csds HcD)
        (v3rpc.authDesc_nodup amds asds HaD) (v3rpc.maintDesc_nodup mmds msds ⟨HmD.1, HmD.2.1⟩) Hrs2 Hrs1
  iframe
  iframe #
  ipureintro
  exact ⟨⟨rfl, rfl, rfl, rfl, Hmeq⟩, rfl⟩

/-- Specialize to the original constructor, with no retained evidence. -/
theorem v3rpc.Server.plain
    (hnew : v3rpc.NewMaintenanceServer.spec (GF := GF))
    (hserver : v3rpc.Server.constructMaintenance (GF := GF) (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) →
      v3rpc.Server.withMaintenance (GF := GF) (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True))) :
    v3rpc.Server.spec (GF := GF) := by
  have hnew' : v3rpc.Server.constructMaintenance (GF := GF) (fun _ _ => iprop(True))
      (fun _ _ _ => iprop(True)) := by
    intro s C hn
    iintro %Φ ⟨#Hp, #Ha, #Hl, #Hw, #Hmv, -, -, -⟩ HΦ
    iapply (hnew s C.A C.lg0 C.wsl hn C.E.γ) $$ []
    · iframe #
    inext
    iintro %v %he
    obtain ⟨pm, hpm⟩ := he
    iapply HΦ
    iexists pm; ipureintro; exact ⟨hpm, trivial⟩
  intro hms s C d gsl gvs hb
  iintro %Φ ⟨#Hp, #Hcfg, Hpre⟩ HΦ
  iapply (hserver hnew' hms s C d gsl gvs hb) $$ [$Hp $Hpre]
  · isplitr
    · itrivial
    iexact Hcfg
  inext
  iintro %gs ⟨%q, %p, %pw, %pa, %ql, %pl, %pc, %pm, %il, %im, %iu, %ims, %is,
    %svcs, %regs, %sregs, %cid, %mid, %lcid, %lmid, %ws, -, Hpost⟩
  iapply HΦ
  iexists q, p, pw, pa, ql, pl, pc, pm, il, im, iu, ims, is, svcs, regs, sregs, cid, mid, lcid, lmid, ws
  iexact Hpost

end proof

end EtcdGrove
end Perennial
