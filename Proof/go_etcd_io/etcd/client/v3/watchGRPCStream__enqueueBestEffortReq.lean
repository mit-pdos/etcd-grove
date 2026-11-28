/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watchGRPCStream__enqueueBestEffortReq.lean` (etcd#21065).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watchGRPCStream__enqueueBestEffortReq
public import Spec.go_uber_org.zap.Logger__Warn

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

theorem watchGRPCStream.enqueueBestEffortReq.wp_proof
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    watchGRPCStream.enqueueBestEffortReq.spec (GF := GF) (hG := hG) := by
  intro V Vu G callSl γs γq L req m
  wp_start as ⟨#Hwgs, Hs, Hsend, %Hwl, #Hup⟩
  ihave #Hwgs' := Hwgs
  iunfold isWGS at Hwgs'
  icases Hwgs' with ⟨%Hwnn, -, -, #Hlg, -, -, -, #Fctx, -, -, -, -, #Fdonec, -, -, #Flg, #HGctx, -,
    -, -, -, #Hdone, -⟩
  ihave #HGc := HGctx
  iNamedPrefix HGc "W"
  iunfold sendH at Hs
  icases Hs with ⟨%cc, %cb, %γcc, %γcb, %oc, %ob, %Eg, Hf, Hwg, %HEg, Ha, #Hinv, #Hcc, Hoc, #Hcb,
    Hob⟩
  iunfold sendFields at Hf
  icases Hf with ⟨Hfc, Hfb⟩
  imod dghostVar_alloc (GF := GF) (none : Option Nat) with ⟨%γe, Hreg⟩
  imod monoListAuthOwn_update_app (GF := GF) [((m, γe) : QE)] $$ Ha with ⟨Ha, #Hlb⟩
  ihave #Hq : iprop(qAt γq L.length m γe) $$ []
  · unfold qAt
    iapply (monoListIdxOwn_get (GF := GF) L.length ((m, γe) : QE)
      (by rw [← HEg, List.length_map]; simp)) $$ Hlb
  wp_auto
  wp_apply +noauto WHDone as %dch %dγ #Hcdone
  wp_auto_lc 2
  ihave Hfin : iprop(cbagOpen ob -∗ sendH Vu G γs γq (L ++ [m]) ∗ ∃ γe : GName, qAt γq L.length m γe)
    $$ [Hfc Hfb Hwg Ha Hoc]
  · iintro Hob
    isplitl
    · unfold sendH sendFields
      iexists cc, cb, γcc, γcb, oc, ob, Eg ++ [((m, γe) : QE)]
      iframe
      iframe #
      ipureintro; rw [List.map_append, HEg]; rfl
    · iexists γe; iexact Hq
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, cb, γcb, req
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iapply isCBag_is_chan $$ Hcb
      unfold nonblockingSendAu
      isplit
      · iapply cbag_nb_send_au γcb cb (sendMsgP Vu γq) ob req _ $$ Hlc1 Hcb Hob [Hreg Hsend]
        · unfold sendMsgP
          iexists m, L.length, γe
          iframe Hreg Hsend
          iframe #
          ipureintro; exact Hwl
        inext
        iintro Hob
        wp_auto
        iapply HΦ
        iapply Hfin $$ Hob
      · itrivial
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, G.donec, G.γdone
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hdone
      iapply blocking_rcv_implies_nonblocking
      iapply broadcast_chan_receive $$ Hdone
      iintro -
      wp_auto
      iapply HΦ
      iapply Hfin $$ Hob
    iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, dγ
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply context.isContextDone_is_chan $$ Hcdone
      iapply blocking_rcv_implies_nonblocking
      iapply context.isContextDone_receive _ _ _ _ $$ Hcdone
      iintro -
      wp_auto
      iapply HΦ
      iapply Hfin $$ Hob
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · -- `default`: the queue full, the request dropped with a warning
    wp_auto
    wp_apply wp_Warn V.lg _ _ $$ []
    · iexact Hlg
    (try wp_auto)
    iapply HΦ
    iapply Hfin $$ Hob

end proof

end EtcdGrove
end Perennial
