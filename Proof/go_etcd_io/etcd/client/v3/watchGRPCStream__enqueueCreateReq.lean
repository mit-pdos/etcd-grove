/-
Proof of `Spec/go_etcd_io/etcd/client/v3/watchGRPCStream__enqueueCreateReq.lean` (etcd#21065).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.watchGRPCStream__enqueueCreateReq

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

theorem watchGRPCStream.enqueueCreateReq.wp_proof :
    watchGRPCStream.enqueueCreateReq.spec (GF := GF) (hG := hG) := by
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
  ihave Hfin : iprop(cbagOpen oc -∗ sendH Vu G γs γq (L ++ [m]) ∗ ∃ γe : GName, qAt γq L.length m γe)
    $$ [Hfc Hfb Hwg Ha Hob]
  · iintro Hoc
    isplitl
    · unfold sendH sendFields
      iexists cc, cb, γcc, γcb, oc, ob, Eg ++ [((m, γe) : QE)]
      iframe
      iframe #
      ipureintro; rw [List.map_append, HEg]; rfl
    · iexists γe; iexact Hq
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Loc, inferInstance, inferInstance, inferInstance, inferInstance, cc, γcc, req
    isplit
    · ipureintro; exact ⟨rfl, rfl⟩
    isplit
    · iapply isCBag_is_chan $$ Hcc
    iapply cbag_send_au γcc cc (sendMsgP Vu γq) oc req _ $$ Hlc1 Hcc Hoc [Hreg Hsend]
    · unfold sendMsgP
      iexists m, L.length, γe
      iframe Hreg Hsend
      iframe #
      ipureintro; exact Hwl
    inext
    iintro Hoc
    wp_auto
    iapply HΦ
    iapply Hfin $$ Hoc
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
    iapply HΦ
    iapply Hfin $$ Hoc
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
    iapply HΦ
    iapply Hfin $$ Hoc
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
