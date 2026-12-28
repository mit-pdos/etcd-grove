/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Etcd__errHandler.lean`: the `select` on the server's `stopping`
channel (#102 item 6), then the two on the stop channel (a broadcast) and the error channel. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__errHandler
public import Spec.go_etcd_io.etcd.server.v3.embed.Etcd__GetLogger
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StoppingNotify

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Etcd.errHandler.wp_proof
    (wp_GetLogger : embed.Etcd.GetLogger.spec (GF := GF) (hG := hG))
    (wp_zapError : zap.Error.spec (GF := GF) (hG := hG))
    (wp_LoggerError : zap.Logger.Error.spec (GF := GF) (hG := hG))
    (wp_StoppingNotify : EtcdServer.StoppingNotify.spec (GF := GF) (hG := hG))
    (wp_LoggerInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    embed.Etcd.errHandler.spec (GF := GF) (hG := hG) := by
  intro e c γ q err
  wp_start as ⟨#He, Hq, Htok⟩
  iunfold embed.etcdShared at He
  icases He with ⟨#Hcfg, #Hlg, #Hpool, Hstop, Hserver, Herr⟩
  icases Hserver with ⟨%srv, #Hsrvf, Hstg⟩
  iunfold embed.serverStopping at Hstg
  icases Hstg with ⟨%stg, #Hstgf, #Hstg⟩
  iunfold stopChan at Hstg
  icases Hstg with ⟨%γst, #Hstg⟩
  icases Hstop with ⟨%stopc, #Hstopf, #Hstopc⟩
  icases Herr with ⟨%errc, #Herrf, #Herrc⟩
  iunfold embed.isStopc at Hstopc
  icases Hstopc with ⟨%γs, #Hbc⟩
  ihave #Hsch := ownBroadcastChan_is_chan _ _ _ _ $$ Hbc
  ihave #Hech := embed.isErrc_chan _ _ $$ Herrc
  wp_auto
  wp_apply wp_StoppingNotify srv stg $$ [$Hpkg3 $Hstgf]
  try wp_auto
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stg, γst
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownStopChan_is_chan $$ Hstg
      iapply blocking_rcv_implies_nonblocking
      iapply stop_chan_receive _ _ _ _ _ $$ Hstg
      iintro ⟨-, -⟩
      -- the server is stopping: the error is only logged
      cases err
      wp_auto
      wp_apply wp_zapError _ $$ [$Hpkg2] as %f -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
      isplitr
      · ipureintro; rfl
      iintro %sl -
      wp_auto
      wp_apply wp_GetLogger e DFrac.discard c γ.logger $$ [$Hpkg $Hcfg $Hpool $Htok] as ⟨-, Htok⟩
      wp_apply wp_LoggerInfo $$ [$Hpkg2 $Hlg]
      all_goals
        (try wp_auto)
        iapply HΦ
        iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial
  cases err
  -- the two `select`s are the same after either branch
  wp_auto
  wp_apply wp_zapError _ $$ [$Hpkg2] as %f -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f]
  isplitr
  · ipureintro; rfl
  iintro %sl -
  wp_auto
  wp_apply wp_GetLogger e DFrac.discard c γ.logger $$ [$Hpkg $Hcfg $Hpool $Htok] as ⟨-, Htok⟩
  wp_apply wp_LoggerError $$ [$Hpkg2 $Hlg]
  all_goals
    (try wp_auto)
    wp_apply_core chan.wp_select_nonblocking
    isplit
    · iapply BigAndL.bigAndL_cons.2
      isplit
      · dsimp only [chan.nonblockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stopc, γs
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hsch
        iapply blocking_rcv_implies_nonblocking
        iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
        iintro -
        wp_auto
        iapply HΦ
        iframe
      iapply BigAndL.bigAndL_nil.2
      itrivial
    wp_auto
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, stopc, γs
      isplit
      · ipureintro; rfl
      isplit
      · iexact Hsch
      iapply broadcast_chan_receive $$ Hbc
      iintro -
      (try wp_auto)
      iapply HΦ
      iframe
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.blockingClausePre]
      iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, errc, γ.errc, _
      isplit
      · ipureintro; exact ⟨rfl, rfl⟩
      isplit
      · iexact Hech
      iapply embed.errc_send_au errc γ q _ $$ Herrc Hq
      iintro Hq
      (try wp_auto)
      iapply HΦ
      iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial

end proof

end EtcdGrove
end Perennial
