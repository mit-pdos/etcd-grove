/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/logUnaryRequestStats.lean` over the function's body (2026-12-28; until then an
axiom of an `opaque` body): the call's duration and the logger's level (zap's `nopCore`), the peer's address (the net model's
`TCPAddr.String`), the sizes (`proto.Size` at the messages' codecs) and the stringers of the four KV requests (the text model), and the log call.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats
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

/-- `proto.Size` at one message type. -/
abbrev v3rpc.SizeAt (I : PbTypeC GF) (t : go.GoType) (R : Loc → I.data.C → IProp GF) : Prop :=
  ∀ (l : Loc) (c : I.data.C),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ R l c }}
    (App (Val (@! google_golang_org.protobuf.proto.Size)) (Val #(interface.mkOk (go.GoType.PointerType t) #l)))
  {{ (n : w64), RET #n; ⌜I.data.size c < 2 ^ 63 → sint.Z n = I.data.size c⌝ }}

set_option hygiene false in
/-- The log call, and the return. -/
local macro "log_finish" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (hExp _ _ _ _ _ _ _ _ _ _) $$ []
  · iframe #
  (try wp_auto)
  iapply HΦ
  itrivial))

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
  ihave #Hcore : lg.[go_uber_org.zap.Logger, go!"core"] ↦□
      interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk $$ []
  · unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
    icases Hlg with ⟨-, #⟨#H, -⟩⟩
    iexact H
  iunfold EtcdPb.reqLogOk at Hreq
  icases Hreq with ⟨#QP, #QR, #QD, #QT⟩
  iunfold EtcdPb.respLogOk at Hresp
  icases Hresp with ⟨#SP, #SR, #SD, #ST⟩
  wp_auto
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %dur -
  wp_method_call
  wp_call
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_if_destruct
  rotate_left
  · simp only [show (zero_val Bool : Bool) = false from rfl, Bool.not_false]
    (try wp_auto)
    iapply HΦ
    itrivial
  simp only [show (zero_val Bool : Bool) = false from rfl, Bool.not_false]
  (try wp_auto)
  wp_apply (hPeer ctx) $$ [] as %pl %pok Hpl
  · iframe Hpeer
  (try wp_auto)
  wp_join iprop(∃ rm : GoString, remote_ptr ↦ rm) with [remote peerInfo Hpl] as ⟨%rm, remote⟩
  · icases Hpl with (%Hok | ⟨-, %pv, %a, %Haddr, Hpv⟩)
    · exact absurd Hok (by decide)
    iStructNamedPrefix Hpv "P"
    rw [Haddr]
    (try wp_auto)
    wp_apply (hAddr a) as %rm -
    (try wp_auto)
    isplitr
    · ipureintro; rfl
    iexists _; iexact remote
  iunfold srvInfoIs at Hinfo
  icases Hinfo with ⟨%fm, #Hfm⟩
  (try wp_auto)
  have hsRR : v3rpc.SizeAt (EtcdPb.pbRangeReqC (GF := GF) (hG := hG)) etcdserverpb.RangeRequest.ty EtcdPb.rangeReqRoC := hSize _ hC.rangeReq
  have hsRP : v3rpc.SizeAt (EtcdPb.pbRangeRespC (GF := GF) (hG := hG)) etcdserverpb.RangeResponse.ty EtcdPb.rangeRespRoC := hSize _ hC.rangeResp
  have hsPR : v3rpc.SizeAt (EtcdPb.pbPutReqC (GF := GF) (hG := hG)) etcdserverpb.PutRequest.ty EtcdPb.putReqRoC := hSize _ hC.putReq
  have hsPP : v3rpc.SizeAt (EtcdPb.pbPutRespC (GF := GF) (hG := hG)) etcdserverpb.PutResponse.ty EtcdPb.putRespRoC := hSize _ hC.putResp
  have hsDR : v3rpc.SizeAt (EtcdPb.pbDelRangeReqC (GF := GF) (hG := hG)) etcdserverpb.DeleteRangeRequest.ty EtcdPb.delRangeReqRoC := hSize _ hC.delReq
  have hsDP : v3rpc.SizeAt (EtcdPb.pbDelRangeRespC (GF := GF) (hG := hG)) etcdserverpb.DeleteRangeResponse.ty EtcdPb.delRangeRespRoC := hSize _ hC.delResp
  have hsOP : v3rpc.SizeAt (EtcdPb.pbReqOpC (GF := GF) (hG := hG)) etcdserverpb.RequestOp.ty EtcdPb.reqOpRoC := hSize _ hC.reqOp
  have hsTP : v3rpc.SizeAt (EtcdPb.pbTxnRespC (GF := GF) (hG := hG)) etcdserverpb.TxnResponse.ty EtcdPb.txnRespRoC := hSize _ hC.txnResp
  rcases resp with ⟨⟨rt, rv⟩⟩ | _
  rotate_left
  · (try wp_auto)
    log_finish
  by_cases hRange : rt = go.GoType.PointerType etcdserverpb.RangeResponse.ty
  · subst hRange
    ispecialize SR $$ %rv %rfl
    icases SR with ⟨%l, %hv, #Hr⟩
    subst hv
    rcases req with ⟨⟨qt, qv⟩⟩ | _
    rotate_left
    · (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count) $$ []
      · unfold EtcdPb.rangeRespRoC EtcdPb.rangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, -, -, -, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hCount l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsRP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    by_cases h2 : qt = go.GoType.PointerType etcdserverpb.RangeRequest.ty
    · subst h2
      ispecialize QR $$ %qv %rfl
      icases QR with ⟨%q, %hqv, %qc, #Hq⟩
      subst hqv
      (try wp_auto)
      wp_apply (hsRR q qc) $$ [] as %n1 -
      · iframe #
      (try wp_auto)
      wp_apply (hRangeS q) $$ [] as %txt -
      · iexists _; iexact Hq
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count) $$ []
      · unfold EtcdPb.rangeRespRoC EtcdPb.rangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, -, -, -, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hCount l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsRP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    · (try wp_auto)
      simp only [h2, ↓reduceIte, decide_false]
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count) $$ []
      · unfold EtcdPb.rangeRespRoC EtcdPb.rangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, -, -, -, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hCount l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsRP l c) $$ [] as %n2 -
      · iframe #
      log_finish
  (try wp_auto)
  simp only [hRange, ↓reduceIte, decide_false]
  (try wp_auto)
  by_cases hPut : rt = go.GoType.PointerType etcdserverpb.PutResponse.ty
  · subst hPut
    ispecialize SP $$ %rv %rfl
    icases SP with ⟨%l, %hv, #Hr⟩
    subst hv
    rcases req with ⟨⟨qt, qv⟩⟩ | _
    rotate_left
    · (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave %hl : ⌜l ≠ null⌝ $$ []
      · unfold EtcdPb.putRespRoC
        icases Hc with ⟨%h, -⟩
        ipureintro; exact h
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hsPP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    by_cases h2 : qt = go.GoType.PointerType etcdserverpb.PutRequest.ty
    · subst h2
      ispecialize QP $$ %qv %rfl
      icases QP with ⟨%q, %hqv, %qc, #Hq⟩
      subst hqv
      (try wp_auto)
      wp_apply (hsPR q qc) $$ [] as %n1 -
      · iframe #
      (try wp_auto)
      ihave #Hred := putReqRoC_redact q qc $$ Hq
      wp_apply (hNewPut q _) $$ [] as %ls #Hls
      · iframe #
      (try wp_auto)
      wp_apply (hPutS ls _) $$ [] as %txt -
      · iframe #
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave %hl : ⌜l ≠ null⌝ $$ []
      · unfold EtcdPb.putRespRoC
        icases Hc with ⟨%h, -⟩
        ipureintro; exact h
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hsPP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    · (try wp_auto)
      simp only [h2, ↓reduceIte, decide_false]
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave %hl : ⌜l ≠ null⌝ $$ []
      · unfold EtcdPb.putRespRoC
        icases Hc with ⟨%h, -⟩
        ipureintro; exact h
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hsPP l c) $$ [] as %n2 -
      · iframe #
      log_finish
  (try wp_auto)
  simp only [hPut, ↓reduceIte, decide_false]
  (try wp_auto)
  by_cases hDeleteRange : rt = go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty
  · subst hDeleteRange
    ispecialize SD $$ %rv %rfl
    icases SD with ⟨%l, %hv, #Hr⟩
    subst hv
    rcases req with ⟨⟨qt, qv⟩⟩ | _
    rotate_left
    · (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted) $$ []
      · unfold EtcdPb.delRangeRespRoC EtcdPb.delRangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hDeleted l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsDP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    by_cases h2 : qt = go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty
    · subst h2
      ispecialize QD $$ %qv %rfl
      icases QD with ⟨%q, %hqv, %qc, #Hq⟩
      subst hqv
      (try wp_auto)
      wp_apply (hsDR q qc) $$ [] as %n1 -
      · iframe #
      (try wp_auto)
      wp_apply (hDelS q) $$ [] as %txt -
      · iexists _; iexact Hq
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted) $$ []
      · unfold EtcdPb.delRangeRespRoC EtcdPb.delRangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hDeleted l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsDP l c) $$ [] as %n2 -
      · iframe #
      log_finish
    · (try wp_auto)
      simp only [h2, ↓reduceIte, decide_false]
      (try wp_auto)
      icases Hr with (%Hn | ⟨%c, #Hc⟩)
      · subst Hn
        (try wp_auto)
        log_finish
      ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted) $$ []
      · unfold EtcdPb.delRangeRespRoC EtcdPb.delRangeRespSubs
        icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, H, -⟩⟩, -⟩
        isplitr
        · ipureintro; exact h
        · iexact H
      icases Hf with ⟨%hl, #Hf⟩
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hDeleted l _) $$ [] as -
      · iframe #; ipureintro; exact hl
      (try wp_auto)
      wp_apply (hsDP l c) $$ [] as %n2 -
      · iframe #
      log_finish
  (try wp_auto)
  simp only [hDeleteRange, ↓reduceIte, decide_false]
  (try wp_auto)
  by_cases hTxn : rt = go.GoType.PointerType etcdserverpb.TxnResponse.ty
  · subst hTxn
    ispecialize ST $$ %rv %rfl
    icases ST with ⟨%l, %hv, #Hr⟩
    subst hv
    icases Hr with (%Hn | ⟨%c, #Hc⟩)
    · subst Hn
      rcases req with ⟨⟨qt, qv⟩⟩ | _
      rotate_left
      · log_finish
      by_cases h2 : qt = go.GoType.PointerType etcdserverpb.TxnRequest.ty
      · subst h2
        ispecialize QT $$ %qv %rfl
        icases QT with ⟨%q, %hqv, -⟩
        subst hqv
        log_finish
      · (try wp_auto)
        simp only [h2, ↓reduceIte, decide_false]
        log_finish
    rcases c with ⟨hh, su, rs, ruf⟩
    ihave #Hf : (⌜l ≠ null⌝ ∗ l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ su) $$ []
    · simp only [EtcdPb.txnRespRoC]
      icases Hc with ⟨%h, ⟨%_, %_, %_, ⟨-, -, H, -⟩⟩, -⟩
      isplitr
      · ipureintro; exact h
      · iexact H
    icases Hf with ⟨%hl, #Hf⟩
    rcases req with ⟨⟨qt, qv⟩⟩ | _
    rotate_left
    · (try wp_auto)
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hsTP l (.mk hh su rs ruf)) $$ [] as %n2 -
      · iframe #
      log_finish
    by_cases h2 : qt = go.GoType.PointerType etcdserverpb.TxnRequest.ty
    rotate_left
    · (try wp_auto)
      simp only [h2, ↓reduceIte, decide_false]
      (try wp_auto)
      simp only [hl, decide_false, Bool.not_false]
      (try wp_auto)
      wp_apply (hsTP l (.mk hh su rs ruf)) $$ [] as %n2 -
      · iframe #
      log_finish
    subst h2
    ispecialize QT $$ %qv %rfl
    icases QT with ⟨%q, %hqv, %qc, #Hq, %hsz⟩
    subst hqv
    rcases qc with ⟨cs, ss, fs, quf⟩
    ihave #Hq' : (⌜q ≠ null⌝ ∗ (emp ∗
        (∃ (s2 : GoSlice) (ps2 : List Loc), q.[etcdserverpb.TxnRequest, go!"Success"] ↦□ s2 ∗ s2 ↦*□ ps2 ∗ EtcdPb.reqOpsRoC ps2 ss) ∗
        (∃ (s3 : GoSlice) (ps3 : List Loc), q.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ s3 ∗ s3 ↦*□ ps3 ∗ EtcdPb.reqOpsRoC ps3 fs)) ∗ emp) $$ []
    · simp only [EtcdPb.txnReqRoC]
      icases Hq with ⟨%h, ⟨-, #A, #B⟩, -⟩
      iframe #
      ipureintro; exact h
    icases Hq' with ⟨%hq, ⟨-, ⟨%s2, %ps2, #HS2, #HS2s, #HS2o⟩, ⟨%s3, %ps3, #HS3, #HS3s, #HS3o⟩⟩, -⟩
    (try wp_auto)
    simp only [hl, decide_false, Bool.not_false]
    (try wp_auto)
    wp_apply (hSucc l su) $$ []
    · iframe #; ipureintro; exact hl
    cases su
    · (try wp_auto)
      wp_apply (hGF q s3) $$ []
      · iframe #; ipureintro; exact hq
      (try wp_auto)
      wp_apply (hGF q s3) $$ []
      · iframe #; ipureintro; exact hq
      (try wp_auto)
      ihave %Hlen := ownSlice_len _ _ _ $$ HS3s
      ihave IH : iprop(∃ (n sz : w64) (rv : Loc),
          "i" ∷ i_ptr ↦ n ∗ "rv" ∷ r_ptr ↦ rv ∗ "reqSize" ∷ reqSize_ptr ↦ sz ∗ "%Hn" ∷ ⌜0 ≤ sint.Z n⌝) $$ [i r reqSize]
      · iexists W64 0, _, _
        iframe
        ipureintro; decide
      wp_for IH
      wp_if_destruct
      · have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s3.len := ⟨Hn, by simpa using Hif⟩
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        have Hlt : sint.nat n < ps3.length := by have := Hlen.1; word
        obtain ⟨o, Ho⟩ : ∃ o, ps3[sint.nat n]? = some o := ⟨_, List.getElem?_eq_getElem Hlt⟩
        wp_apply wp_load_slice_index s3 (sint.Z n) ps3 DFrac.discard o Hn $$ [] as -
        · iframe #; ipureintro; exact Ho
        ihave #Hop := v3rpc.reqOpsRoC_lookup ps3 fs _ o Ho $$ HS3o
        icases Hop with ⟨%oc, #Hop⟩
        (try wp_auto)
        wp_apply (hsOP o oc) $$ [] as %n1 -
        · iframe #
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _, _
        iframe
        ipureintro; word
      · (try wp_auto)
        wp_apply (hNewTxn q) $$ [] as %sp #Hsp
        · iexists _; iframe Hq; ipureintro; exact hsz
        iunfold txn.stringerOk at Hsp
        icases Hsp with ⟨%si, %Hsi, #HS⟩
        obtain rfl := GoInterface.ok.inj Hsi
        (try wp_auto)
        wp_apply HS as %txt -
        (try wp_auto)
        simp only [hl, decide_false, Bool.not_false]
        (try wp_auto)
        wp_apply (hsTP l (.mk hh _ rs ruf)) $$ [] as %n2 -
        · iframe #
        log_finish
    · (try wp_auto)
      wp_apply (hGS q s2) $$ []
      · iframe #; ipureintro; exact hq
      (try wp_auto)
      wp_apply (hGS q s2) $$ []
      · iframe #; ipureintro; exact hq
      (try wp_auto)
      ihave %Hlen := ownSlice_len _ _ _ $$ HS2s
      ihave IH : iprop(∃ (n sz : w64) (rv : Loc),
          "i" ∷ i_ptr ↦ n ∗ "rv" ∷ r_ptr ↦ rv ∗ "reqSize" ∷ reqSize_ptr ↦ sz ∗ "%Hn" ∷ ⌜0 ≤ sint.Z n⌝) $$ [i r reqSize]
      · iexists W64 0, _, _
        iframe
        ipureintro; decide
      wp_for IH
      wp_if_destruct
      · have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s2.len := ⟨Hn, by simpa using Hif⟩
        simp only [Hbnd, _root_.and_self, ↓reduceIte]
        have Hlt : sint.nat n < ps2.length := by have := Hlen.1; word
        obtain ⟨o, Ho⟩ : ∃ o, ps2[sint.nat n]? = some o := ⟨_, List.getElem?_eq_getElem Hlt⟩
        wp_apply wp_load_slice_index s2 (sint.Z n) ps2 DFrac.discard o Hn $$ [] as -
        · iframe #; ipureintro; exact Ho
        ihave #Hop := v3rpc.reqOpsRoC_lookup ps2 ss _ o Ho $$ HS2o
        icases Hop with ⟨%oc, #Hop⟩
        (try wp_auto)
        wp_apply (hsOP o oc) $$ [] as %n1 -
        · iframe #
        (try wp_auto)
        wp_for_post
        iframe
        iexists n + W64 1, _, _
        iframe
        ipureintro; word
      · (try wp_auto)
        wp_apply (hNewTxn q) $$ [] as %sp #Hsp
        · iexists _; iframe Hq; ipureintro; exact hsz
        iunfold txn.stringerOk at Hsp
        icases Hsp with ⟨%si, %Hsi, #HS⟩
        obtain rfl := GoInterface.ok.inj Hsi
        (try wp_auto)
        wp_apply HS as %txt -
        (try wp_auto)
        simp only [hl, decide_false, Bool.not_false]
        (try wp_auto)
        wp_apply (hsTP l (.mk hh _ rs ruf)) $$ [] as %n2 -
        · iframe #
        log_finish
  (try wp_auto)
  simp only [hTxn, ↓reduceIte, decide_false]
  (try wp_auto)
  log_finish

end proof

end EtcdGrove
end Perennial
