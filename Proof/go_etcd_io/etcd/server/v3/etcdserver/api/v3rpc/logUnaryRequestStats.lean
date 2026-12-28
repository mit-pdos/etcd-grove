/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/logUnaryRequestStats.lean` over the function's body (2026-12-28; until then an
axiom of an `opaque` body): the call's duration and the logger's level (zap's `nopCore`), the peer's address (the net model's
`TCPAddr.String`), the sizes (`proto.Size` at the messages' codecs) and the stringers of the four KV requests (the text model), and the log call.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logGenericRequestStats
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logExpensiveRequestStats
public import Spec.google_golang_org.grpc.peer.FromContext
public import Spec.google_golang_org.protobuf.proto.SizePb
public import Net.Spec.net.TCPAddr__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__GetCount
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__GetDeleted
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnResponse__GetSucceeded
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetSuccess
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.TxnRequest__GetFailure
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggablePutRequest
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.loggablePutRequest__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.NewLoggableTxnRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.RedactOfRoC
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnResponseOwn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.InvWarn
public import Perennial.Proof.time.Since

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option goose.wp.extras true

/-- A frozen operation list's element, frozen. -/
theorem v3rpc.reqOpsRoC_lookup : ∀ (ps : List Loc) (cs : List EtcdPb.ReqOpC) (i : Nat) (p : Loc), ps[i]? = some p →
    EtcdPb.reqOpsRoC (GF := GF) ps cs ⊢ ∃ c, EtcdPb.reqOpRoC p c
  | [], _, i, p, h => by simp at h
  | _ :: _, [], _, _, _ => by simp only [EtcdPb.reqOpsRoC]; iintro %h; exact h.elim
  | q :: qs, c :: cs, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [EtcdPb.reqOpsRoC]
    iintro ⟨H, -⟩
    iexists c; iexact H
  | q :: qs, c :: cs, i + 1, p, h => by
    simp only [EtcdPb.reqOpsRoC]
    iintro ⟨-, H⟩
    iapply v3rpc.reqOpsRoC_lookup qs cs i p (by simpa using h) $$ H

/-- The callees' results `logUnaryRequestStats` calls on the messages (the codecs' contracts, for `proto.Size`). -/
structure v3rpc.LogCodecs : Prop where
  rangeReq : PbCodecOk (EtcdPb.pbRangeReqC (GF := GF) (hG := hG))
  rangeResp : PbCodecOk (EtcdPb.pbRangeRespC (GF := GF) (hG := hG))
  putReq : PbCodecOk (EtcdPb.pbPutReqC (GF := GF) (hG := hG))
  putResp : PbCodecOk (EtcdPb.pbPutRespC (GF := GF) (hG := hG))
  delReq : PbCodecOk (EtcdPb.pbDelRangeReqC (GF := GF) (hG := hG))
  delResp : PbCodecOk (EtcdPb.pbDelRangeRespC (GF := GF) (hG := hG))
  reqOp : PbCodecOk (EtcdPb.pbReqOpC (GF := GF) (hG := hG))
  txnResp : PbCodecOk (EtcdPb.pbTxnRespC (GF := GF) (hG := hG))

set_option maxHeartbeats 8000000 in
theorem v3rpc.logUnaryRequestStats.wp_proof
    (hPeer : peer.FromContext.spec (GF := GF) (hG := hG))
    (hAddr : _root_.Perennial.net.TCPAddr.String.spec (GF := GF) (hG := hG))
    (hSize : proto.SizePb.spec (GF := GF) (hG := hG))
    (hC : v3rpc.LogCodecs (GF := GF) (hG := hG))
    (hCount : RangeResponse.GetCount.spec (GF := GF) (hG := hG))
    (hDeleted : DeleteRangeResponse.GetDeleted.spec (GF := GF) (hG := hG))
    (hSucc : TxnResponse.GetSucceeded.spec (GF := GF) (hG := hG))
    (hGS : TxnRequest.GetSuccess.spec (GF := GF) (hG := hG))
    (hGF : TxnRequest.GetFailure.spec (GF := GF) (hG := hG))
    (hRangeS : RangeRequest.String.spec (GF := GF) (hG := hG))
    (hDelS : DeleteRangeRequest.String.spec (GF := GF) (hG := hG))
    (hNewPut : NewLoggablePutRequest.spec (GF := GF) (hG := hG))
    (hPutS : loggablePutRequest.String.spec (GF := GF) (hG := hG))
    (hNewTxn : NewLoggableTxnRequest.spec (GF := GF) (hG := hG))
    (hGen : v3rpc.logGenericRequestStats.spec (GF := GF) (hG := hG))
    (hExp : v3rpc.logExpensiveRequestStats.spec (GF := GF) (hG := hG)) :
    v3rpc.logUnaryRequestStats.spec (GF := GF) (hG := hG) := by
  intro ctx lg warn info start req resp
  wp_start as ⟨#Hlg, #Hinfo, #Hpeer, #Hreq, #Hresp⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlg
  ihave #Hlg' := Hlg
  iunfold zapLoggerOk zap.nopLogger zap.nopLoggerB at Hlg'
  icases Hlg' with ⟨-, #⟨#Hcore, -, -, -, -, -, -, -, -, -⟩⟩
  iunfold EtcdPb.reqLogOk at Hreq
  icases Hreq with ⟨#QP, #QR, #QD, #QT⟩
  iunfold EtcdPb.respLogOk at Hresp
  icases Hresp with ⟨#SP, #SR, #SD, #ST⟩
  wp_auto
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %dur -
  wp_method_call
  wp_call
  wp_auto
  trace_state
  sorry

end proof

end EtcdGrove
end Perennial
