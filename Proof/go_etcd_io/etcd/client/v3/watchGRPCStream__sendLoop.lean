/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watchGRPCStream__sendLoop.lean` (etcd#21065).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watchGRPCStream__sendLoop

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem watchGRPCStream.sendLoop.wp_proof :
    watchGRPCStream.sendLoop.spec (GF := GF) (hG := hG) := by
  intro V Vu G callSl wc γs Md Dn cd' γq cc cb γcc γcb oc ob
  wp_start as ⟨Hlt, #Hwgs, #Hcs, #Hinv, #Hcc, #Hcb, Hres⟩
  ihave #Hwgs' := Hwgs
  iunfold isWGS at Hwgs'
  icases Hwgs' with ⟨%Hwnn, -, -, -, -, -, -, #Fctx, -, -, -, -, #Fdonec, -, -, -, #HGctx, -,
    -, -, -, #Hdone, -⟩
  ihave #HGc := HGctx
  iNamedPrefix HGc "W"
  iunfold v3rpc.cliWatchStreamIs at Hcs
  iunfold cliBidiStreamIs at Hcs
  icases Hcs with ⟨%ci, %Hci, -, -, -, -, #HAu⟩
  subst Hci
  iunfold cliSendAuIs at HAu
  iunfold sendLoopRes at Hres
  iunfold sendFields at Hres
  icases Hres with ⟨Hfc, Hfb⟩
  wp_auto
  ihave HI : iprop("Hlt" ∷ levelTok 0 ∗
      "Hfc" ∷ wgsF G.wgs go!"sendCreatec" ↦{DFrac.own (1 : Qp).half} cc ∗
      "Hfb" ∷ wgsF G.wgs go!"sendBestEffortc" ↦{DFrac.own (1 : Qp).half} cb) $$ [Hlt Hfc Hfb]
  · iframe
  wp_for HI
  wp_apply +noauto WHDone as %dch %dγ #Hcdone
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, cc, γcc
    isplit
    · ipureintro; rfl
    isplit
    · iapply isCBag_is_chan $$ Hcc
    iapply cbag_recv_au γcc cc (sendMsgP Vu γq) oc _ $$ Hlc1 Hcc
    inext
    iintro %v %ok Hv
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      unfold sendLoopRes sendFields
      iframe
    · simp only [↓reduceIte]
      iunfold sendMsgP at Hv
      icases Hv with ⟨%m, %e, %γe, Hsend, %Hwl, #Hup, #Hq, Hreg⟩
      wp_auto
      wp_apply HAu $$ %v %m %(levelTok 0) %iprop(True) [Hlt Hsend Hreg] as %err ⟨Hlt, -, Hr⟩
      · isplitr
        · ipureintro; rfl
        iframe Hlt Hsend
        isplitr
        · ipureintro; exact Hwl
        iapply sendInv_au Vu γs γq m e γe $$ [Hreg]
        iframe Hreg
        iframe #
      icases Hr with (⟨%He, -⟩ | %Hne)
      · subst He
        wp_auto
        wp_for_post
        simp only [named]
        iframe
      · cases err with
        | nil => exact absurd rfl Hne
        | ok ei =>
          wp_auto
          wp_for_post
          iapply HΦ
          iframe
          unfold sendLoopRes sendFields
          iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, cb, γcb
    isplit
    · ipureintro; rfl
    isplit
    · iapply isCBag_is_chan $$ Hcb
    iapply cbag_recv_au γcb cb (sendMsgP Vu γq) ob _ $$ Hlc1 Hcb
    inext
    iintro %v %ok Hv
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      unfold sendLoopRes sendFields
      iframe
    · simp only [↓reduceIte]
      iunfold sendMsgP at Hv
      icases Hv with ⟨%m, %e, %γe, Hsend, %Hwl, #Hup, #Hq, Hreg⟩
      wp_auto
      wp_apply HAu $$ %v %m %(levelTok 0) %iprop(True) [Hlt Hsend Hreg] as %err ⟨Hlt, -, Hr⟩
      · isplitr
        · ipureintro; rfl
        iframe Hlt Hsend
        isplitr
        · ipureintro; exact Hwl
        iapply sendInv_au Vu γs γq m e γe $$ [Hreg]
        iframe Hreg
        iframe #
      icases Hr with (⟨%He, -⟩ | %Hne)
      · subst He
        wp_auto
        wp_for_post
        simp only [named]
        iframe
      · cases err with
        | nil => exact absurd rfl Hne
        | ok ei =>
          wp_auto
          wp_for_post
          iapply HΦ
          iframe
          unfold sendLoopRes sendFields
          iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, G.donec, G.γdone
    isplit
    · ipureintro; rfl
    isplit
    · iapply ownBroadcastChan_is_chan $$ Hdone
    iapply broadcast_chan_receive $$ Hdone
    iintro -
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    unfold sendLoopRes sendFields
    iframe
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, dγ
    isplit
    · ipureintro; rfl
    isplit
    · iapply context.isContextDone_is_chan $$ Hcdone
    iapply context.isContextDone_receive _ _ _ _ $$ Hcdone
    iintro -
    wp_auto
    wp_for_post
    iapply HΦ
    iframe
    unfold sendLoopRes sendFields
    iframe
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
