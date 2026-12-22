/-
Proof of the spec of the same name (until 2026-12-22 the axiom `v3rpc.logUnaryRequestStats.implOk`, over an
opaque body). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logGenericRequestStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logExpensiveRequestStats
public import Spec.google_golang_org.grpc.peer.FromContext
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__GetCount
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__GetDeleted
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__GetSucceeded
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetSuccess
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetFailure
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggableTxnRequest
public import Perennial.Spec.time.Since

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- An element of a frozen `RequestOp` list is frozen. -/
private theorem reqOpsRoC_lookup : ∀ (ps : List Loc) (cs : List ReqOpC) (i : Nat) (p : Loc),
    ps[i]? = some p → (reqOpsRoC (GF := GF) ps cs ⊢ ∃ c : ReqOpC, reqOpRoC p c)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by unfold reqOpsRoC; iintro H; iexfalso; iexact H
  | q :: qs, c :: cs, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold reqOpsRoC
    iintro ⟨H, -⟩
    iexists c; iexact H
  | q :: qs, c :: cs, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    unfold reqOpsRoC
    iintro ⟨-, H⟩
    iapply reqOpsRoC_lookup qs cs i p h $$ H

/-- `peerInfo.Addr.String()` of the transport's peer: some string. -/
private theorem peerHeld_addr (p : Loc) :
    peer.peerHeld (GF := GF)
      (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty) #p) ⊢
    ∃ (pv : google_golang_org.grpc.peer.Peer) (a : Loc),
      ⌜pv.Addr' = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPAddr.ty) #a⌝ ∗ p ↦□ pv := by
  unfold peer.peerHeld
  iintro (%h | ⟨%l, %pv, %a, %la, %h, #Hl⟩)
  · exact absurd rfl (h _ rfl)
  · obtain ⟨h1, h2, -, -⟩ := h
    simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h1
    have := go.intoVal_inj h1.2
    subst this
    iexists pv, a
    iframe Hl
    ipureintro; exact h2

set_option maxHeartbeats 4000000 in
theorem v3rpc.logUnaryRequestStats.wp_proof
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_FromContext : peer.FromContext.spec (GF := GF) (hG := hG))
    (wp_Size : proto.SizePb.spec (GF := GF) (hG := hG))
    (hRangeReq : PbCodecOk (GF := GF) pbRangeReqC) (hPutReq : PbCodecOk (GF := GF) pbPutReqC)
    (hDelRangeReq : PbCodecOk (GF := GF) pbDelRangeReqC) (hReqOp : PbCodecOk (GF := GF) pbReqOpC)
    (hRangeResp : PbCodecOk (GF := GF) pbRangeRespC) (hPutResp : PbCodecOk (GF := GF) pbPutRespC)
    (hDelRangeResp : PbCodecOk (GF := GF) pbDelRangeRespC) (hTxnResp : PbCodecOk (GF := GF) pbTxnRespC)
    (wp_GetCount : RangeResponse.GetCount.spec (GF := GF) (hG := hG))
    (wp_GetDeleted : DeleteRangeResponse.GetDeleted.spec (GF := GF) (hG := hG))
    (wp_GetSucceeded : TxnResponse.GetSucceeded.spec (GF := GF) (hG := hG))
    (wp_GetSuccess : TxnRequest.GetSuccess.spec (GF := GF) (hG := hG))
    (wp_GetFailure : TxnRequest.GetFailure.spec (GF := GF) (hG := hG))
    (wp_RangeStr : RangeRequest.String.spec (GF := GF) (hG := hG))
    (wp_DelStr : DeleteRangeRequest.String.spec (GF := GF) (hG := hG))
    (wp_PutStr : loggablePutRequest.String.spec (GF := GF) (hG := hG))
    (wp_NewPut : NewLoggablePutRequest.spec (GF := GF) (hG := hG))
    (wp_NewTxn : NewLoggableTxnRequest.spec (GF := GF) (hG := hG))
    (wp_generic : v3rpc.logGenericRequestStats.spec (GF := GF) (hG := hG))
    (wp_expensive : v3rpc.logExpensiveRequestStats.spec (GF := GF) (hG := hG)) :
    v3rpc.logUnaryRequestStats.spec (GF := GF) (hG := hG) := by
  intro ctx lg warn info start req resp
  wp_start as ⟨#Hlg, #Hinfo, #Hpeer, #Hreq, #Hresp⟩
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_apply (wp_Since _) $$ [$Hmclk] as %d -
  trace_state
  sorry

end proof

end EtcdGrove
end Perennial
