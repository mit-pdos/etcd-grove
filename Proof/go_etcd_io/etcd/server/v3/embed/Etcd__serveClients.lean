/-
Proof of `embed.Etcd.serveClients.law` (`StartParts.lean`; `server/embed/etcd.go:759`), for a configuration without TLS, gateway or options of a
program's own (`embed.clientsCfgOk`) and one client address. Lean-first, no Rocq counterpart.

What the member gives is the hypothesis `hV`: from the server whose peers are served (`V`) and what came with the listener (`X`), the client address's
protocol, a thread's token, the health checks' facts, the right to register promhttp's metrics, and the server that `serve` serves.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServeClientsLaws
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__serve
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__startHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__errHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__grpcGatewayDial
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty
public import Spec.google_golang_org.grpc.KeepaliveEnforcementPolicy
public import Proof.go_etcd_io.etcd.server.v3.embed.StartRange
public import Proof.net.http.AxiomsCore

@[expose] public section

set_option maxRecDepth 100000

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

theorem embed.Etcd.serveClients.wp_proof [ThreadBoundLe GF (2 ^ 30)] (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (Hl : Loc → IProp GF) (X : IProp GF) (V W : Loc → IProp GF) (hfit : grpcRepliesFit)
    (hV : ∀ srv, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ V srv ∗ X ⊢ |={⊤}=>
      (∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc) ∗ levelTok 1 ∗ Hl srv ∗ embed.metricsRights ∗
        embed.clientMember U srv ∗ W srv)
    (wp_serve : ∀ σ : NetSlotGS, embed.serveCtx.serve.spec (GF := GF) (hG := hG) (π := π) (σ := σ) la Svc U)
    (wp_startHandler : embed.Etcd.startHandler.spec (GF := GF) (hG := hG))
    (wp_errHandler : embed.Etcd.errHandler.spec (GF := GF) (hG := hG))
    (wp_grpcGatewayDial : embed.Etcd.grpcGatewayDial.spec (GF := GF) (hG := hG))
    (wp_Empty : transport.TLSInfo.Empty.spec (GF := GF) (hG := hG))
    (wp_NewServeMux : http.NewServeMux_spec (GF := GF) (hG := hG))
    (wp_KEP : grpc.KeepaliveEnforcementPolicy.spec (GF := GF) (hG := hG))
    (wp_KP : grpc.KeepaliveParams.lawDefaults (GF := GF) (hG := hG))
    (wp_HandleDebug : etcdhttp.HandleDebug.law (GF := GF) (hG := hG))
    (wp_HandleVersion : etcdhttp.HandleVersion.law (GF := GF) (hG := hG))
    (wp_HandleMetrics : etcdhttp.HandleMetrics.law (GF := GF) (hG := hG))
    (wp_HandleHealth : embed.clientHealth.law (GF := GF) (hG := hG) Hl) :
    embed.Etcd.serveClients.law (GF := GF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗ X)) V W := by
  intro e c us γ srv sctxs sc u hc
  have hlt := threadBound_gt (GF := GF)
  unfold http.NewServeMux_spec at wp_NewServeMux
  wp_start as ⟨#Hrun, Hh, #Hsctxs, #Hmap, Hsc, HVs⟩
  ihave #Hr := Hrun
  iunfold embed.etcdRunning at Hr
  iNamed Hr
  ihave #Hsh := Hshared
  iunfold embed.etcdShared at Hsh
  iNamed Hsh
  -- the configuration's fields
  have hw0 : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_ClientTLSInfo (structFieldRef Etcd go!"cfg" e) c DFrac.discard
  icases hw0.access_strict $$ Hcfg with ⟨#F0, -⟩
  clear hw0
  have hw1 : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_GRPCKeepAliveMinTime (structFieldRef Etcd go!"cfg" e) c DFrac.discard
  icases hw1.access_strict $$ Hcfg with ⟨#F1, -⟩
  clear hw1
  have hw2 : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_GRPCKeepAliveInterval (structFieldRef Etcd go!"cfg" e) c DFrac.discard
  icases hw2.access_strict $$ Hcfg with ⟨#F2, -⟩
  clear hw2
  have hw3 : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_GRPCKeepAliveTimeout (structFieldRef Etcd go!"cfg" e) c DFrac.discard
  icases hw3.access_strict $$ Hcfg with ⟨#F3, -⟩
  clear hw3
  have hw4 : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.embed.Config.Config_access_load_GRPCAdditionalServerOptions (structFieldRef Etcd go!"cfg" e) c DFrac.discard
  icases hw4.access_strict $$ Hcfg with ⟨#F4, -⟩
  clear hw4
  rw [hc.keepalive.1, hc.keepalive.2.1, hc.keepalive.2.2, hc.noOptions]
  -- the listener, without what came with it
  ihave ⟨Hsc, HX, #HhttpOnly⟩ : iprop(embed.ownServeCtx (fun l => lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc))) c.logger' u sc ∗ X ∗
      (structFieldRef serveCtx go!"httpOnly" sc) ↦□ false) $$ [Hsc]
  · iunfold embed.ownServeCtx at Hsc
    simp only [named]
    icases Hsc with ⟨%l, %ch, %γc, %mh, #H1, H2, #H3, ⟨H4, HX⟩, #H5, #H6, #H7, #H8, #H9, #H10, #H11, H12⟩
    iframe HX H11
    iunfold embed.ownServeCtx
    simp only [named]
    iexists l, ch, γc, mh
    iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  iapply fupd_wp
  imod hV srv $$ [$Hpkg $HVs $HX] with ⟨⟨%σ, #Haddr⟩, Ht, Hhl, Hmr, Hmem, HW⟩
  imodintro
  (try wp_auto)
  wp_apply wp_Empty c.ClientTLSInfo' as %b %hb
  have hbt : b = true := hb.2 hc.noTLS
  subst hbt
  (try wp_auto)
  wp_apply wp_NewServeMux as %mux Hmux
  (try wp_auto)
  wp_apply wp_HandleDebug mux [] (by simp) $$ [Hmux] as ⟨%h1, -, Hmux⟩
  · iframe Hmux
  (try wp_auto)
  wp_apply wp_HandleVersion mux _ ([] ++ [(go!"/debug/vars", h1)]) (by simp) $$ [Hmux] as ⟨%h2, -, Hmux⟩
  · iframe Hmux
  (try wp_auto)
  wp_apply wp_HandleMetrics mux (([] ++ [(go!"/debug/vars", h1)]) ++ [(go!"/version", h2)]) (by simp) $$ [Hmux Hmr] as ⟨%h3, -, Hmux⟩
  · iframe Hmux Hmr
  (try wp_auto)
  wp_apply wp_HandleHealth c.logger' mux srv ((([] ++ [(go!"/debug/vars", h1)]) ++ [(go!"/version", h2)]) ++ [(go!"/metrics", h3)]) (by simp) $$ [Hmux Hhl]
  · iframe Hmux Hhl; try iframe #
  (try wp_auto)
  wp_apply wp_KEP as %o1 #Ho1
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) [o1]
  isplitr
  · ipureintro; rfl
  iintro %s1 ⟨Hs1, -⟩
  (try wp_auto)
  ihave #Hn0 : (slice.nil : GoSlice) ↦*□ ([] : List GoInterface) $$ []
  · iapply ownSlice_nil
  ihave Hc0 : ownSliceCap GoInterface slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  wp_apply (wp_slice_append_persistent (V := GoInterface) slice.nil [] _ [o1] (DFrac.own 1)) $$ [Hn0 Hc0 Hs1] as %g1 ⟨#Hg1, Hc1, -⟩
  · iframe #; iframe
  (try wp_auto)
  rw [show ({ MaxConnectionIdle' := 0, MaxConnectionAge' := 0, MaxConnectionAgeGrace' := 0, Time' := W64 7200000000000, Timeout' := W64 20000000000 } :
    google_golang_org.grpc.keepalive.ServerParameters) = embed.keepaliveDefaults from rfl]
  wp_apply wp_KP as %o2 #Ho2
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoInterface) [o2]
  isplitr
  · ipureintro; rfl
  iintro %s2 ⟨Hs2, -⟩
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ _ [o2] (DFrac.own 1)) $$ [Hc1 Hs2] as %g2 ⟨#Hg2, Hc2, -⟩
  · iframe; iframe #
  (try wp_auto)
  wp_apply (wp_slice_append_persistent (V := GoInterface) _ _ slice.nil [] (DFrac.own 1)) $$ [Hc2] as %g3 ⟨#Hg3, -, -⟩
  · iframe; iframe #
    iapply ownSlice_nil
  (try wp_auto)
  -- no context is for HTTP only
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply embed.range_single iprop(sctx_ptr ↦ null ∗ (structFieldRef serveCtx go!"httpOnly" sc) ↦□ false) iprop(True) $$ [-]
  rotate_left
  · iframe Hmap HhttpOnly sctx
    iintro -
    try wp_auto
    ipersist e
    ipersist mux
    ipersist gopts
    ipersist splitHTTP
    wp_func_lits
    wp_bind (App (App (Val (map.forRange _ _)) _) _)
    iapply embed.range_single iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ sctx_ptr ↦ null ∗ e_ptr ↦□ e ∗ mux_ptr ↦□ mux ∗
        gopts_ptr ↦□ g3 ∗ splitHTTP_ptr ↦□ false ∗ embed.etcdShared e c γ ∗ (structFieldRef Etcd go!"Server" e) ↦□ srv ∗
        grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc ∗ g3 ↦*□ ([] ++ [o1] ++ [o2] ++ []) ∗ grpcSrvOpt o1 .neutral ∗
        grpc.keepaliveOpt o2 embed.keepaliveDefaults ∗ embed.ownHandlers e γ ∗ levelTok 1 ∗ embed.clientMember U srv ∗
        embed.ownServeCtx (fun l => lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc))) c.logger' u sc)
      (embed.ownHandlers e γ) $$ [-]
    rotate_left
    · iframe Hmap Hh Ht Hmem Hsc sctx
      iframe #
      iintro ⟨-, Hh⟩
      try wp_auto
      iapply HΦ
      iframe
    clear hV wp_Empty wp_KEP wp_KP wp_HandleDebug wp_HandleVersion wp_HandleMetrics wp_HandleHealth
    iintro ⟨#Hpkg, sctx, #e, #mux, #gopts, #splitHTTP, #Hshared, #Hsrv, #Haddr, #Hg3, #Ho1, #Ho2, Hh, Ht, Hmem, Hsc⟩
    wp_auto
    ipersist s
    wp_apply wp_startHandler e c γ _ $$ [Hh Ht Hmem Hsc] as ⟨Hh, -⟩
    · iframe Hh Ht; iframe #
      iintro %q Hq Htk
      wp_auto
      wp_apply wp_grpcGatewayDial e c γ false hc.noGateway
      · iframe #
      (try wp_auto)
      icases (embed.errSend_half γ q).1 $$ Hq with ⟨Hq1, Hq2⟩
      wp_apply (wp_serve σ sc c.logger' srv _ u (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty) #mux) _ func.nil g3
        ([] ++ [o1] ++ [o2] ++ []) (embed.errSend γ q.half)) $$ [Hsc Hmem Hq1 Hq2 Htk] as %serr ⟨Hq1, Hq2, Htk⟩
      · iframe Hsc Hmem Hq1 Hq2 Htk; iframe #
        isplitr
        · ileft; ipureintro; exact hfit
        isplitr
        · ipureintro; right; exact http.handlerRegOk_ptr _ _
        isplitr
        · unfold embed.errHandlerOk
          iintro !> %err Htk Hq
          icases (threadTokFrom_succ (GF := GF) 1 hlt).1 $$ Htk with ⟨Ht, Htk⟩
          iapply wp_errHandler e c γ q.half err $$ [Hq Ht]
          · iframe Hq Ht; iframe #
            isplitr
            · iPkgInit
            isplitr <;> iPkgInit
          inext
          iintro ⟨Hq, Ht⟩
          iframe Hq
          isplitr
          · ipureintro; rfl
          iapply (threadTokFrom_succ (GF := GF) 1 hlt).2
          iframe
        simp only [List.nil_append, List.append_nil, List.cons_append]
        iapply BigSepL.bigSepL_cons.2
        isplitr
        · unfold embed.clientOptOk; ileft; iexact Ho1
        iapply BigSepL.bigSepL_singleton.2
        unfold embed.clientOptOk; iright; iexact Ho2
      (try wp_auto)
      iexists serr
      iframe Htk
      isplitr
      · ipureintro; rfl
      iapply (embed.errSend_half γ q).2
      iframe
    (try wp_auto)
    iframe Hh
    ipureintro; rfl
  iintro ⟨sctx, #HhttpOnly⟩
  wp_auto
  isplitr
  · ipureintro; rfl
  itrivial

end proof

end EtcdGrove
end Perennial
