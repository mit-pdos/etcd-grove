/-
Proof of `embed.serveCtx.serve.spec`. Lean-first, no Rocq counterpart.

Hypotheses that are not specs of a proved function (`ServeParts.lean`'s header): `law_Server`, `law_grpcServe` (which stands for `Serve` and `Stop`),
`law_preface`, `law_httpServe`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__serve
public import Proof.go_etcd_io.etcd.server.v3.embed.PeerParts
public import Proof.net.http.ServeNoConnProposal
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__close
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__createMux
public import Spec.go_etcd_io.etcd.server.v3.embed.serveCtx__startHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.createAccessController
public import Spec.go_etcd_io.etcd.server.v3.embed.configureHTTPServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StoppingNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.New
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.NewElectionServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.NewLockServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3election.v3electionpb.RegisterElectionServer
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3lock.v3lockpb.RegisterLockServer
public import Spec.github_com.soheilhy.cmux.New
public import Spec.github_com.soheilhy.cmux.HTTP1
public import Spec.github_com.soheilhy.cmux.HTTP2
public import Spec.github_com.soheilhy.cmux.cMux__Match
public import Spec.github_com.soheilhy.cmux.cMux__Serve
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.String
public import Perennial.Spec.log.New

@[expose] public section

set_option maxRecDepth 100000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (serveCtx)
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σ : NetSlotGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

omit [HasExt netExt] π σ in
/-- The law of `http.Server.Serve`'s body, of the method. -/
private theorem http_Serve_noConn (h : http.ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl) (s : Loc)
    (sv : _root_.Perennial.net.http.Server) (l : GoInterface) :
    ⊢ {{ s ↦ sv ∗ http.httpSrvCfgOk (GF := GF) sv ∗ ⌜sv.ErrorLog' ≠ null⌝ ∗ lisServe l (fun _ => iprop(False)) }}
        (App (Val (s @!! go.GoType.PointerType _root_.Perennial.net.http.Server.ty @!! go!"Serve")) (Val #l))
      {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ !> Hpre HΦ
  wp_method_call
  wp_apply (h s sv l) $$ [Hpre] as %err -
  · iexact Hpre
  iapply HΦ; itrivial

theorem embed.serveCtx.serve.wp_proof (la : GoString) (Svc : GrpcSvc GF) (U : Loc → v3rpc.GrpcCfg GF → IProp GF)
    (law_Server : embed.clientServer.law (GF := GF) (hG := hG) Svc U)
    (law_grpcServe : embed.grpcServeStop.law (GF := GF) (hG := hG))
    (law_preface : embed.grpcPreface.law Svc)
    (law_httpServe : http.ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl)
    (wp_close : embed.serveCtx.close.specServed (GF := GF) (hG := hG))
    (wp_createMux : embed.serveCtx.createMux.spec (GF := GF) (hG := hG))
    (wp_startHandler : embed.serveCtx.startHandler.spec (GF := GF) (hG := hG))
    (wp_createAccessController : embed.createAccessController.spec (GF := GF) (hG := hG))
    (wp_configureHTTPServer : embed.configureHTTPServer.spec (GF := GF) (hG := hG))
    (wp_StoppingNotify : EtcdServer.StoppingNotify.spec (GF := GF) (hG := hG))
    (wp_ReadyNotify : EtcdServer.ReadyNotify.specAt (GF := GF) (hG := hG))
    (wp_v3client : v3client.New.spec (GF := GF) (hG := hG))
    (wp_NewElection : v3election.NewElectionServer.spec (GF := GF) (hG := hG))
    (wp_NewLock : v3lock.NewLockServer.spec (GF := GF) (hG := hG))
    (wp_RegElection : v3electionpb.RegisterElectionServer.spec (GF := GF) (hG := hG))
    (wp_RegLock : v3lockpb.RegisterLockServer.spec (GF := GF) (hG := hG))
    (wp_New : cmux.New.spec (GF := GF) (hG := hG))
    (wp_HTTP1 : cmux.HTTP1.spec (GF := GF) (hG := hG))
    (wp_HTTP2 : cmux.HTTP2.spec (GF := GF) (hG := hG))
    (wp_Match : cmux.cMux.Match.spec (GF := GF) (hG := hG))
    (wp_Serve : cmux.cMux.Serve.spec (GF := GF) (hG := hG))
    (wp_logNew : _root_.Perennial.log.New.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Error : zap.Error.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) :
    embed.serveCtx.serve.spec (GF := GF) (hG := hG) la Svc U := by
  intro _ sc lg s tls u handler errh dial gsl gvs S hq
  wp_start as ⟨Hsc, #Haddr, #Hfit, Hm, %hh, #Herr, HS1, HS2, #Hgsl, #Hopts, Htk⟩
  have hb : threadBound GF ≤ 2 ^ 30 := ThreadBoundLe.le (GF := GF) (2 ^ 30)
  have hlt := threadBound_gt (GF := GF)
  iunfold embed.ownServeCtx at Hsc
  icases Hsc with ⟨%l, %ch, %γ, %mh, Hsc⟩
  iNamed Hsc
  iunfold embed.clientMember at Hm
  icases Hm with ⟨%stopping, %cfg, %P, Hm⟩
  iNamed Hm
  ihave #Hb := Sbase
  iunfold embed.isServeCtxBase at Hb
  iNamed Hb
  icases embed.lisClosable_addr l $$ Sclosable with ⟨%ii, %jj, %hii, #Haddrm, #Hstr⟩
  subst hii
  iunfold fmt.stringMethodSpec at Hstr
  ihave #Hio : (_root_.Perennial.io.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.io.isInit_access
    iPkgInit
  iNamed Hio
  iclear HDiscard
  -- the channel of the servers, and the group of the two goroutines
  iapply fupd_wp
  imod embed.isServers_init γ embed.sentServers $$ Sown with ⟨%γt, #Hsrvs, Hstok⟩
  imod embed.ownGroup_init _ hb $$ Swg with Hg
  imodintro
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply wp_logNew as %lgr ⟨%hlgr, Hlgr⟩
  rw [show _root_.Perennial.log.isDiscardWriter (interface.mkOk _root_.Perennial.io.discard.ty #_root_.Perennial.io.discard.mk) = true from
    _root_.Perennial.log.isDiscardWriter_discard]
  (try wp_auto)
  wp_apply wp_StoppingNotify s stopping $$ []
  · iframe #
  (try wp_auto)
  wp_apply wp_ReadyNotify s P $$ [] as %rdc ⟨%γr, #Hrdc⟩
  · iframe #
  (try wp_auto)
  ihave #Hstopc := Mstopc
  iunfold stopChan at Hstopc
  icases Hstopc with ⟨%γs, #Hstopc⟩
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · -- the server stops: `serve` returns an error, after `sctx.close()`
    simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stopping, γs
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownStopChan_is_chan $$ Hstopc
    iapply stop_chan_receive _ _ _ _ _ $$ Hstopc
    iintro ⟨-, -⟩
    wp_auto
    wp_apply _root_.Perennial.errors.wp_New_errorString as %serr -
    (try wp_auto)
    wp_apply wp_close lg sc ch γ γt embed.sentServers $$ [Sonce Hstok] as -
    · iframe #
      unfold embed.ctxCloser
      ileft; iexists false; iframe Sonce Hstok
    (try wp_auto)
    iapply HΦ
    iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  rotate_left
  · iapply BigAndL.bigAndL_nil.2; itrivial
  simp only [chan.blockingClausePre]
  iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, rdc, γr
  isplit
  · ipureintro; rfl
  isplit
  · iapply ownBroadcastChan_is_chan $$ Hrdc
  iapply broadcast_chan_receive $$ Hrdc
  iintro ⟨#HP, -⟩
  -- the member is ready: what it gives for its services
  iapply (wp_notCrashed_acc _ _ rfl)
  iintro Hnc
  imod HP with HP'
  imod Mup $$ HP' Hnc with ⟨Hnc, %C, %d, #Mok, #Mwpi, %Mwpile, Mlg, MU⟩
  imodintro
  iframe Hnc
  wp_auto
  wp_apply wp_Info lg _ _ $$ []
  · iframe #
  (try wp_auto)
  wp_apply (wp_New _ la _ _) $$ [SL] as %m Hmux
  · iframe #; iframe SL
  (try wp_auto)
  wp_apply (wp_v3client s C d hq) $$ [Mlg] as %c ⟨-, Mlg⟩
  · iframe Mlg; iframe #; ipureintro; exact Mwpile
  (try wp_auto)
  wp_apply (wp_NewElection c) as %sve Hsve
  iunfold v3election.isElectionService at Hsve
  icases Hsve with ⟨%el, ⟨%hel, -⟩, -⟩
  subst hel
  (try wp_auto)
  wp_apply (wp_NewLock c) as %svl Hsvl
  iunfold v3lock.isLockService at Hsvl
  icases Hsvl with ⟨%lk, ⟨%hlk, -⟩, -⟩
  subst hlk
  (try wp_auto)
  -- no gateway
  have hgwf : AccessStrict (PROP := IProp GF) _ _ _ _ :=
    go_etcd_io.etcd.server.v3.config.ServerConfig.ServerConfig_access_load_EnableGRPCGateway (srvCfgAddr s) cfg DFrac.discard
  icases hgwf.access_strict $$ Mcfg with ⟨#Hgw, -⟩
  clear hgwf
  rw [Mgw]
  (try wp_auto)
  -- the HTTP server
  wp_apply (wp_createMux sc mh DFrac.discard DFrac.discard handler) $$ [] as %hmux -
  · iframe #; ipureintro; exact hh
  (try wp_auto)
  wp_apply (wp_createAccessController lg s hmux) $$ [] as %ac %lg' -
  (try wp_auto)
  wp_apply (wp_configureHTTPServer _ _ cfg) $$ [«$r0»] as %h2l %h2 ⟨Hsv, Hh2⟩
  · iexact «$r0»
  (try wp_auto)
  -- the gRPC server
  wp_apply (law_Server s C d gsl gvs) $$ [Mlg MU Htk] as %gs ⟨%ics, %sics, %regs, %sregs, Hgs, #Hserves, Htk⟩
  · iframe Mlg MU Htk; iframe #; ipureintro; exact Mwpile
  (try wp_auto)
  wp_apply (wp_RegElection gs _ ics sics _ regs sregs) $$ [Hgs] as Hgs
  · iframe #; iframe Hgs
    ipureintro
    exact ⟨by unfold v3rpc.serverSvcs; decide, v3electionpb.electionSrvOk_ptr el⟩
  (try wp_auto)
  wp_apply (wp_RegLock gs _ ics sics _ _ _) $$ [Hgs] as Hgs
  · iframe #; iframe Hgs
    ipureintro
    exact ⟨by unfold v3rpc.serverSvcs; decide, v3lockpb.lockSrvOk_ptr lk⟩
  (try wp_auto)
  icases (threadTokFrom_succ (GF := GF) 1 hlt).1 $$ Htk with ⟨Ht, Htk'⟩
  -- the two listeners, each served by a goroutine
  wp_apply wp_HTTP1 as %f1 #Hf1
  (try wp_auto)
  wp_apply (wp_slice_literal (V := _root_.Perennial.github_com.soheilhy.cmux.Matcher) (l := [f1]))
  isplitr
  · ipureintro; rfl
  iintro %sl1 ⟨Hsl1, -⟩
  (try wp_auto)
  wp_apply (wp_Match m _ la _ _ cmux.prefaceOk (fun _ => False) _ [f1]) $$ [Hmux Hsl1] as %l1 ⟨Hmux, Hl1, -⟩
  · iframe Hmux Hsl1; iframe #
    iapply embed.sentOk_grpc la Svc law_preface
  (try wp_auto)
  ipersist srv
  ipersist httpl
  wp_apply (wp_startHandler sc errh _ _ S (fun _ => S)) $$ [Hg Ht HS1 Hl1 Hsv Hh2 Hlgr] as ⟨Hg, Ht⟩
  · iframe Hg Ht; iframe #
    isplitl
    · iintro Htk
      wp_auto
      wp_apply (http_Serve_noConn law_httpServe _ _ l1) $$ [Hsv Hh2 Hlgr Hl1] as %serr -
      · iframe Hsv
        isplitl [Hh2 Hlgr]
        · unfold http.httpSrvCfgOk
          isplitr
          · ipureintro; rfl
          isplitl [Hlgr]
          · iright
            iunfold log.ownLoggerDiscard at Hlgr
            icases Hlgr with ⟨-, -, -, Hd⟩
            iexact Hd
          · iright; iexists h2, _; iexact Hh2
        isplitr
        · ipureintro; exact hlgr
        iapply embed.lisServe_noMatch l1 la _ _ _ $$ Hl1
      (try wp_auto)
      iexists serr
      iframe Htk HS1
      ipureintro; rfl
    · iintro %err Htk HS
      isplit
      · iintro -; iframe
      · iintro -
        iunfold embed.errHandlerOk at Herr
        iapply Herr $$ %err Htk HS
  (try wp_auto)
  wp_apply wp_HTTP2 as %f2 #Hf2
  (try wp_auto)
  wp_apply (wp_slice_literal (V := _root_.Perennial.github_com.soheilhy.cmux.Matcher) (l := [f2]))
  isplitr
  · ipureintro; rfl
  iintro %sl2 ⟨Hsl2, -⟩
  (try wp_auto)
  wp_apply (wp_Match m _ la _ _ (fun _ => True) (· = cmux.preface) _ [f2]) $$ [Hmux Hsl2] as %l2 ⟨Hmux, Hl2, -⟩
  · iframe Hmux Hsl2; iframe #
    isplitl
    · iapply BigSepL.bigSepL_singleton.2; iapply Hf2
    · iapply cmux.sentOk_true
  (try wp_auto)
  ipersist gs
  ipersist grpcl
  iunfold embed.servesBeside at Hserves
  ihave Hsv := Hserves $$ %(interface.mkOk (go.GoType.PointerType v3election.electionServer.ty) #el) %(interface.mkOk (go.GoType.PointerType v3lock.lockServer.ty) #lk)
  icases Hsv with ⟨%hnd, #Hsv⟩
  rw [List.append_assoc regs, List.append_assoc sregs]
  ihave Hgtok := embed.grpcServeTok_mux gs l2 la (· = cmux.preface) Svc ics sics
    ((v3rpc.serverSvcs ++ [go!"v3electionpb.Election"]) ++ [go!"v3lockpb.Lock"]) _ _ hnd $$ [Hl2 Hgs]
  · iframe Hl2 Hgs; iframe #
  wp_apply (wp_startHandler sc errh _ _ iprop(S ∗ embed.grpcStopOk gs) (fun _ => iprop(S ∗ embed.grpcStopOk gs))) $$ [Hg Ht HS2 Hgtok] as ⟨Hg, Ht⟩
  · iframe Hg Ht; iframe #
    isplitl
    · iintro Htk
      wp_auto
      wp_apply (law_grpcServe gs l2 la Svc) $$ [Hgtok] as %serr Hstop
      · iframe Hgtok
      (try wp_auto)
      iexists serr
      iframe Htk HS2 Hstop
      ipureintro; rfl
    · iintro %err Htk ⟨HS, Hstop⟩
      isplit
      · iintro -; iframe
      · iintro -
        iunfold embed.errHandlerOk at Herr
        iapply wp_wand $$ [Htk HS]
        · iapply Herr $$ %err Htk HS
        iintro %v ⟨%hv, Htk, HS⟩
        iframe Htk HS Hstop
        ipureintro; exact hv
  (try wp_auto)
  -- the servers, for `Etcd.Close`
  ipersist «$v»
  wp_bind (App (App (Val (chan.send _)) _) _)
  iapply chan.wp_send ch _ γ $$ Schan
  iintro -
  iapply embed.isServers_send γ γt embed.sentServers
  iframe Hsrvs Hstok
  isplitr
  · imodintro
    unfold embed.sentServers
    iexists gs, _
    iexact «$v»
  iintro Hstok
  (try wp_auto)
  wp_apply wp_String as %z1 -
  (try wp_auto)
  wp_apply Haddrm
  (try wp_auto)
  wp_apply Hstr
  iintro %ustr
  (try wp_auto)
  wp_apply wp_String as %z2 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [z1, z2]
  isplitr
  · ipureintro; rfl
  iintro %sl3 -
  (try wp_auto)
  wp_apply wp_Info lg _ _ $$ []
  · iframe #
  (try wp_auto)
  -- `m.Serve()`
  iapply fupd_wp
  imod cmux.muxOpen_start m _ la _ _ $$ Hmux with ⟨Hmux, -⟩
  imodintro
  wp_apply (wp_Serve m la _ _) $$ [Hmux Ht] as %merr ⟨Hmerr, Ht⟩
  · iframe Hmux Ht
  iunfold netErrOk at Hmerr
  icases Hmerr with ⟨%ie, ⟨%hmerr, -⟩, -⟩
  subst hmerr
  (try wp_auto)
  wp_apply wp_close lg sc ch γ γt embed.sentServers $$ [Sonce Hstok] as #Hclosed
  · iframe #
    unfold embed.ctxCloser
    ileft; iexists true; iframe Sonce Hstok
  (try wp_auto)
  wp_apply embed.ownGroup_Wait wp_Wait _ _ $$ [Hg] as ⟨HP, -⟩
  · iframe Hg
  (try wp_auto)
  icases HP with ⟨⟨-, HS1⟩, HS2, Hstop⟩
  -- the deferred functions: `gs.Stop()`, then `sctx.close()` once more
  wp_apply wp_Error as %z3 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [z3]
  isplitr
  · ipureintro; rfl
  iintro %sl4 -
  (try wp_auto)
  wp_apply wp_Warn lg _ _ $$ []
  · iframe #
  (try wp_auto)
  ihave Hstop := embed.grpcStopOk_run gs $$ Hstop
  wp_apply Hstop
  (try wp_auto)
  wp_apply wp_Error as %z4 -
  (try wp_auto)
  wp_apply wp_slice_literal (V := _root_.Perennial.go_uber_org.zap.zapcore.Field) [z4]
  isplitr
  · ipureintro; rfl
  iintro %sl5 -
  (try wp_auto)
  wp_apply wp_Warn lg _ _ $$ []
  · iframe #
  (try wp_auto)
  wp_apply wp_close lg sc ch γ γt embed.sentServers $$ [] as -
  · iframe #
    unfold embed.ctxCloser
    iright; iexact Hclosed
  (try wp_auto)
  iapply HΦ
  iframe HS1 HS2
  iapply (threadTokFrom_succ (GF := GF) 1 hlt).2
  iframe

end proof

end EtcdGrove
end Perennial
