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
public import Net.Proof.net.TCPAddr__String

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

/-- A zap logger's core is `zapcore`'s `nopCore`. -/
private theorem zapLoggerOk_core (l : Loc) :
    zapLoggerOk (GF := GF) l ⊢ l.[go_uber_org.zap.Logger, go!"core"] ↦□
      interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk := by
  unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  iintro ⟨-, #⟨#H, -⟩⟩
  iexact H

/-- A request that is not a `*T`, or is one and frozen. -/
private theorem reqLogAt_cases (req : GoInterface) (T : go.GoType) (P : Loc → IProp GF)
    (h : req = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), req = interface.mkOk t #l) :
    reqLogAt req T P ⊢
      ⌜req = GoInterface.nil ∨ ∃ (t : go.GoType) (l : Loc), t ≠ go.GoType.PointerType T ∧ req = interface.mkOk t #l⌝ ∨
        ∃ l : Loc, ⌜req = interface.mkOk (go.GoType.PointerType T) #l⌝ ∗ P l := by
  unfold reqLogAt
  iintro #H
  rcases h with rfl | ⟨t, l, rfl⟩
  · ileft; ipureintro; left; rfl
  by_cases ht : t = go.GoType.PointerType T
  · subst ht
    iright
    iexists l
    isplitr; · ipureintro; rfl
    iapply H
    ipureintro; rfl
  · ileft; ipureintro; right; exact ⟨t, l, ht, rfl⟩

/-- A frozen `RangeResponse`'s `Count`. -/
private theorem rangeResp_count (l : Loc) (c : RangeRespC) :
    rangeRespRoC (GF := GF) l c ⊢ l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count := by
  unfold rangeRespRoC rangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, -, -, -, #H, -⟩, -⟩
  iexact H

/-- A frozen `DeleteRangeResponse`'s `Deleted`. -/
private theorem delRangeResp_deleted (l : Loc) (c : DelRangeRespC) :
    delRangeRespRoC (GF := GF) l c ⊢ l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted := by
  unfold delRangeRespRoC delRangeRespSubs
  iintro ⟨-, ⟨%ph, %ss, %ps, -, #H, -⟩, -⟩
  iexact H

/-- A frozen `TxnResponse`'s `Succeeded`. -/
private theorem txnResp_succeeded (l : Loc) (t : TxnRespC) :
    txnRespRoC (GF := GF) l t ⊢ ∃ b : Bool, l.[etcdserverpb.TxnResponse, go!"Succeeded"] ↦□ b := by
  obtain ⟨h, s, rs, uf⟩ := t
  unfold txnRespRoC
  iintro ⟨-, ⟨%ph, %s3, %ps3, -, -, #H, -⟩, -⟩
  iexists s
  iexact H

/-- A frozen `TxnRequest`'s `Success` and `Failure`. -/
private theorem txnReq_ops (l : Loc) (t : TxnReqC) :
    txnReqRoC (GF := GF) l t ⊢ ⌜l ≠ null⌝ ∗
      (∃ (sl : GoSlice) (ps : List Loc) (cs : List ReqOpC),
        l.[etcdserverpb.TxnRequest, go!"Success"] ↦□ sl ∗ sl ↦*□ ps ∗ reqOpsRoC ps cs) ∗
      ∃ (sl : GoSlice) (ps : List Loc) (cs : List ReqOpC),
        l.[etcdserverpb.TxnRequest, go!"Failure"] ↦□ sl ∗ sl ↦*□ ps ∗ reqOpsRoC ps cs := by
  obtain ⟨cs, ss, fs, uf⟩ := t
  unfold txnReqRoC
  iintro ⟨%h, ⟨-, ⟨%s2, %ps2, H1, H2, H3⟩, ⟨%s3, %ps3, H4, H5, H6⟩⟩, -⟩
  isplitr; · ipureintro; exact h
  isplitl [H1 H2 H3]
  · iexists s2, ps2, ss; iframe
  · iexists s3, ps3, fs; iframe

/-- `proto.Size(m)` of a frozen `*T`, `T` a type with a codec: it returns. -/
private theorem size_at (wp_Size : proto.SizePb.spec (GF := GF) (hG := hG)) (I : PbTypeC GF) (hI : PbCodecOk I)
    (T : go.GoType) (hT : I.data.ty = T) (l : Loc) (c : I.data.C) (R : IProp GF) (hR : R ⊢ I.data.roC l c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ R }}
      (App (Val (@! google_golang_org.protobuf.proto.Size)) (Val #(interface.mkOk (go.GoType.PointerType T) #l)))
    {{ (n : w64), RET #n; True }} := by
  subst hT
  iintro %Φ ⟨#Hpk, HR⟩ HΦ
  ihave HR := hR $$ HR
  wp_apply (wp_Size I hI l c) $$ [$Hpk $HR] as %n -
  iapply HΦ
  itrivial

/-- `nopCore.Enabled` returns some boolean (`false`; the proof below covers both, so the debug log's call too). -/
private theorem nopCore_enabled (lvl : w8) :
    {{ (True : IProp GF) }}
      (App (Val #(methods go_uber_org.zap.zapcore.nopCore.ty go!"Enabled" #go_uber_org.zap.zapcore.nopCore.mk))
        (Val #lvl))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ - HΦ
  wp_method_call
  wp_call
  wp_auto
  iapply HΦ
  itrivial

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
  wp_start as ⟨#Hlg, #Hinfo, #Hpeer, Hreq, #Hresp⟩
  iunfold v3rpc.learnerReqOk at Hreq
  icases Hreq with ⟨%Hreqs, -, #Hql⟩
  iunfold kvReqLogOk at Hql
  icases Hql with ⟨#Qr, #Qp, #Qd, #Qt⟩
  iunfold srvRespShow at Hresp
  icases Hresp with ⟨%Hresps, #Rr, #Rp, #Rd, #Rt⟩
  iunfold srvInfoIs at Hinfo
  icases Hinfo with ⟨%fm, #Hfm⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  imod machineClockLb_min with #Hmclk
  wp_auto
  wp_apply (wp_Since _) $$ [$Hmclk] as %d -
  -- the logger's core, `zapcore`'s `nopCore`, has no level enabled
  ihave #Hcore := zapLoggerOk_core lg $$ Hlg
  wp_method_call
  wp_call
  wp_auto
  wp_apply nopCore_enabled as %dbg -
  wp_join iprop(∃ a : Bool, "enabledDebugLevel" ∷ enabledDebugLevel_ptr ↦ a) with [enabledDebugLevel]
    as ⟨%dbgOn, enabledDebugLevel⟩
  wp_join iprop(∃ a : Bool, "expensiveRequest" ∷ expensiveRequest_ptr ↦ a) with [expensiveRequest]
    as ⟨%exp, expensiveRequest⟩
  wp_join (Q := fun v => iprop(⌜v = if dbgOn || exp then executeVal else returnVal #()⌝ ∗
      "expensiveRequest" ∷ expensiveRequest_ptr ↦ exp)) at next with [expensiveRequest]
    as ⟨%hv, expensiveRequest⟩
  · cases dbgOn <;> cases exp <;> wp_auto <;> (isplitr; · ipureintro; rfl) <;> iexact expensiveRequest
  subst hv
  by_cases hon : (dbgOn || exp) = true
  rotate_left
  · rw [ite_eq_right hon]
    wp_auto
    iapply HΦ
    itrivial
  rw [ite_eq_left hon]
  wp_auto
  wp_apply (wp_FromContext ctx) $$ [$Hpeer] as %p %ok #Hp
  wp_join iprop(∃ s : GoString, "remote" ∷ remote_ptr ↦ s) with [remote peerInfo] as ⟨%rem, remote⟩
  · icases Hp with (%h | ⟨-, #Hh⟩)
    · exact absurd h.1 (by simp)
    ihave #Ha := peerHeld_addr p $$ Hh
    icases Ha with ⟨%pv, %a, %ha, #Hpv⟩
    ihave #Hps := typedPointsto_split _ _ _ $$ Hpv
    simp only [TypedPointsto.typedPointstoDef]
    icases Hps with ⟨#HA, -⟩
    rw [ha]
    wp_auto
    wp_method_call
    unfold _root_.Perennial.net.TCPAddr.String.impl
    wp_auto
    wp_apply net.wp_extAnyString as %sa
    wp_join_done
  -- the switch on the response's type
  wp_join iprop(∃ (qc rc qs rs : w64) (cont : GoString),
      "reqCount" ∷ reqCount_ptr ↦ qc ∗ "respCount" ∷ respCount_ptr ↦ rc ∗ "reqSize" ∷ reqSize_ptr ↦ qs ∗
      "respSize" ∷ respSize_ptr ↦ rs ∗ "reqContent" ∷ reqContent_ptr ↦ cont) at next
    with [req reqCount respCount reqSize respSize reqContent]
    as ⟨%qc, %rc, %qs, %rs, %cont, reqCount, respCount, reqSize, respSize, reqContent⟩
  rotate_left
  · cases dbgOn
    · have hexp : exp = true := by simpa using hon
      subst hexp
      wp_auto
      wp_apply wp_expensive $$ [$Hlg]
      iapply HΦ
      itrivial
    · wp_auto
      wp_apply wp_generic $$ [$Hlg]
      iapply HΦ
      itrivial
  rcases Hresps with rfl | ⟨t, l, rfl⟩
  · wp_auto
    wp_join_done
  by_cases h1 : t = go.GoType.PointerType etcdserverpb.RangeResponse.ty
  · subst h1
    ihave #Hr : iprop(⌜l = null⌝ ∨ ∃ c : RangeRespC, rangeRespRoC l c) $$ []
    · iunfold respShowAt at Rr
      iapply Rr
      ipureintro; rfl
    ihave #Hq := reqLogAt_cases req etcdserverpb.RangeRequest.ty _ Hreqs $$ Qr
    icases Hq with (%hq | ⟨%l', %hq, ⟨%o, #Hro⟩, %cq, #Hrc⟩)
    · rcases hq with rfl | ⟨t', l', hne, rfl⟩
      · wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        ihave #Hcnt := rangeResp_count l c $$ Hc
        wp_apply (wp_GetCount l c.count) $$ []
        · iframe #; ipureintro; exact hl
        wp_apply (size_at wp_Size pbRangeRespC hRangeResp etcdserverpb.RangeResponse.ty rfl l c (rangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
      · wp_auto
        simp only [hne, ite_false, decide_false]
        wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        ihave #Hcnt := rangeResp_count l c $$ Hc
        wp_apply (wp_GetCount l c.count) $$ []
        · iframe #; ipureintro; exact hl
        wp_apply (size_at wp_Size pbRangeRespC hRangeResp etcdserverpb.RangeResponse.ty rfl l c (rangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
    · subst hq
      wp_auto
      wp_apply (size_at wp_Size pbRangeReqC hRangeReq etcdserverpb.RangeRequest.ty rfl l' cq (rangeReqRoC l' cq) .rfl) $$ [$Hpb $Hrc] as %n1 -
      ihave #HrcE : iprop(∃ rc : RangeReqC, rangeReqRoC l' rc) $$ []
      · iexists cq; iexact Hrc
      wp_apply (wp_RangeStr l' o) $$ [$Hro $HrcE] as %s1 -
      by_cases hl : l = null
      · subst hl
        wp_auto
        wp_join_done
      icases Hr with (%hl' | ⟨%c, #Hc⟩)
      · exact absurd hl' hl
      simp only [hl, decide_false]
      wp_auto
      ihave #Hcnt := rangeResp_count l c $$ Hc
      wp_apply (wp_GetCount l c.count) $$ []
      · iframe #; ipureintro; exact hl
      wp_apply (size_at wp_Size pbRangeRespC hRangeResp etcdserverpb.RangeResponse.ty rfl l c (rangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
      wp_join_done
  by_cases h2 : t = go.GoType.PointerType etcdserverpb.PutResponse.ty
  · subst h2
    ihave #Hr : iprop(⌜l = null⌝ ∨ ∃ c : PutRespC, putRespRoC l c) $$ []
    · iunfold respShowAt at Rp
      iapply Rp
      ipureintro; rfl
    ihave #Hq := reqLogAt_cases req etcdserverpb.PutRequest.ty _ Hreqs $$ Qp
    icases Hq with (%hq | ⟨%l', %hq, %cq, #Hrc⟩)
    · rcases hq with rfl | ⟨t', l', hne, rfl⟩
      · wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbPutRespC hPutResp etcdserverpb.PutResponse.ty rfl l c (putRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
      · wp_auto
        simp only [hne, ite_false, decide_false]
        wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbPutRespC hPutResp etcdserverpb.PutResponse.ty rfl l c (putRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
    · subst hq
      wp_auto
      wp_apply (size_at wp_Size pbPutReqC hPutReq etcdserverpb.PutRequest.ty rfl l' cq (putReqRoC l' cq) .rfl) $$ [$Hpb $Hrc] as %n1 -
      wp_apply (wp_NewPut l' cq) $$ [$Hrc] as %pl %ks %vn ⟨#Hpl, -, #Hks⟩
      wp_apply (wp_PutStr pl _ cq.key) $$ [$Hpl $Hks] as %s1 -
      by_cases hl : l = null
      · subst hl
        wp_auto
        wp_join_done
      icases Hr with (%hl' | ⟨%c, #Hc⟩)
      · exact absurd hl' hl
      simp only [hl, decide_false]
      wp_auto
      wp_apply (size_at wp_Size pbPutRespC hPutResp etcdserverpb.PutResponse.ty rfl l c (putRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
      wp_join_done
  by_cases h3 : t = go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty
  · subst h3
    ihave #Hr : iprop(⌜l = null⌝ ∨ ∃ c : DelRangeRespC, delRangeRespRoC l c) $$ []
    · iunfold respShowAt at Rd
      iapply Rd
      ipureintro; rfl
    ihave #Hq := reqLogAt_cases req etcdserverpb.DeleteRangeRequest.ty _ Hreqs $$ Qd
    icases Hq with (%hq | ⟨%l', %hq, %cq, #Hrc⟩)
    · rcases hq with rfl | ⟨t', l', hne, rfl⟩
      · wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        ihave #Hcnt := delRangeResp_deleted l c $$ Hc
        wp_apply (wp_GetDeleted l c.deleted) $$ []
        · iframe #; ipureintro; exact hl
        wp_apply (size_at wp_Size pbDelRangeRespC hDelRangeResp etcdserverpb.DeleteRangeResponse.ty rfl l c (delRangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
      · wp_auto
        simp only [hne, ite_false, decide_false]
        wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        ihave #Hcnt := delRangeResp_deleted l c $$ Hc
        wp_apply (wp_GetDeleted l c.deleted) $$ []
        · iframe #; ipureintro; exact hl
        wp_apply (size_at wp_Size pbDelRangeRespC hDelRangeResp etcdserverpb.DeleteRangeResponse.ty rfl l c (delRangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
    · subst hq
      wp_auto
      wp_apply (size_at wp_Size pbDelRangeReqC hDelRangeReq etcdserverpb.DeleteRangeRequest.ty rfl l' cq (delRangeReqRoC l' cq) .rfl) $$ [$Hpb $Hrc] as %n1 -
      wp_apply (wp_DelStr l' cq) $$ [$Hrc] as %s1 -
      by_cases hl : l = null
      · subst hl
        wp_auto
        wp_join_done
      icases Hr with (%hl' | ⟨%c, #Hc⟩)
      · exact absurd hl' hl
      simp only [hl, decide_false]
      wp_auto
      ihave #Hcnt := delRangeResp_deleted l c $$ Hc
      wp_apply (wp_GetDeleted l c.deleted) $$ []
      · iframe #; ipureintro; exact hl
      wp_apply (size_at wp_Size pbDelRangeRespC hDelRangeResp etcdserverpb.DeleteRangeResponse.ty rfl l c (delRangeRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
      wp_join_done
  by_cases h4 : t = go.GoType.PointerType etcdserverpb.TxnResponse.ty
  · subst h4
    ihave #Hr : iprop(⌜l = null⌝ ∨ ∃ c : TxnRespC, txnRespRoC l c) $$ []
    · iunfold respShowAt at Rt
      iapply Rt
      ipureintro; rfl
    ihave #Hq := reqLogAt_cases req etcdserverpb.TxnRequest.ty _ Hreqs $$ Qt
    icases Hq with (%hq | ⟨%l', %hq, ⟨%tm, #Hrt⟩, %cq, #Hrc⟩)
    · rcases hq with rfl | ⟨t', l', hne, rfl⟩
      · wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbTxnRespC hTxnResp etcdserverpb.TxnResponse.ty rfl l c (txnRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
      · wp_auto
        simp only [hne, ite_false, decide_false]
        wp_auto
        by_cases hl : l = null
        · subst hl
          wp_auto
          wp_join_done
        icases Hr with (%hl' | ⟨%c, #Hc⟩)
        · exact absurd hl' hl
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbTxnRespC hTxnResp etcdserverpb.TxnResponse.ty rfl l c (txnRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
    · subst hq
      by_cases hl : l = null
      · subst hl
        wp_auto
        wp_join_done
      icases Hr with (%hl' | ⟨%c, #Hc⟩)
      · exact absurd hl' hl
      wp_auto
      simp only [hl, decide_false]
      wp_auto
      ihave #Hsu := txnResp_succeeded l c $$ Hc
      icases Hsu with ⟨%b, #Hsu⟩
      ihave #Hops := txnReq_ops l' cq $$ Hrc
      icases Hops with ⟨%hl2, ⟨%sl, %ps, %cs, #Hs1, #Hs2, #Hs3⟩, ⟨%sl', %ps', %cs', #Hf1, #Hf2, #Hf3⟩⟩
      wp_apply (wp_GetSucceeded l b) $$ []
      · iframe #; ipureintro; exact hl
      wp_if_destruct
      · wp_apply (wp_GetFailure l' sl') $$ []
        · iframe #; ipureintro; exact hl2
        wp_apply (wp_GetFailure l' sl') $$ []
        · iframe #; ipureintro; exact hl2
        ihave %Hsll := ownSlice_len _ _ _ $$ Hf2
        ihave IH : iprop(∃ (n q : w64) (rv : Loc),
            "i" ∷ i_ptr ↦ n ∗ "r" ∷ r_ptr ↦ rv ∗ "reqSize" ∷ reqSize_ptr ↦ q ∗ "%Hn" ∷ ⌜0 ≤ sint.Z n⌝) $$ [i r reqSize]
        · iexists W64 0, W64 0, _
          iframe
          ipureintro; decide
        wp_for IH
        by_cases Hif : sint.Z n < sint.Z (sl').len
        · have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z (sl').len := ⟨Hn, Hif⟩
          simp only [decide_eq_true Hif, decide_true, ↓reduceIte]
          wp_auto
          simp only [Hbnd, _root_.and_self, ↓reduceIte]
          have Hlt : sint.nat n < ps'.length := by have := Hsll.1; word
          obtain ⟨p1, Hp1⟩ : ∃ p, ps'[sint.nat n]? = some p := ⟨_, List.getElem?_eq_getElem Hlt⟩
          wp_apply wp_load_slice_index sl' (sint.Z n) ps' DFrac.discard p1 Hn $$ [] as -
          · iframe Hf2; ipureintro; exact Hp1
          ihave #Hop := reqOpsRoC_lookup ps' cs' _ p1 Hp1 $$ Hf3
          icases Hop with ⟨%cop, #Hop⟩
          (try wp_auto)
          wp_apply (size_at wp_Size pbReqOpC hReqOp etcdserverpb.RequestOp.ty rfl p1 cop (reqOpRoC p1 cop) .rfl) $$ [$Hpb $Hop] as %n3 -
          wp_for_post
          iframe
          iexists n + W64 1, _, p1
          iframe
          ipureintro; word
        rw [decide_eq_false Hif]
        simp only [false_neq_true, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
        wp_auto
        ihave #HrcE : iprop(∃ rc : TxnReqC, txnReqRoC l' rc) $$ []
        · iexists cq; iexact Hrc
        wp_apply (wp_NewTxn l' tm) $$ [$Hrt $HrcE] as %ts #Hts
        iunfold txn.stringerOk at Hts
        icases Hts with ⟨%si, %Hsi, #Hts⟩
        simp only [interface.mkOk, GoInterface.ok.injEq] at Hsi
        subst Hsi
        (try wp_auto)
        wp_apply Hts as %s1 -
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbTxnRespC hTxnResp etcdserverpb.TxnResponse.ty rfl l c (txnRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
      · wp_apply (wp_GetSuccess l' sl) $$ []
        · iframe #; ipureintro; exact hl2
        wp_apply (wp_GetSuccess l' sl) $$ []
        · iframe #; ipureintro; exact hl2
        ihave %Hsll := ownSlice_len _ _ _ $$ Hs2
        ihave IH : iprop(∃ (n q : w64) (rv : Loc),
            "i" ∷ i_ptr ↦ n ∗ "r" ∷ r_ptr ↦ rv ∗ "reqSize" ∷ reqSize_ptr ↦ q ∗ "%Hn" ∷ ⌜0 ≤ sint.Z n⌝) $$ [i r reqSize]
        · iexists W64 0, W64 0, _
          iframe
          ipureintro; decide
        wp_for IH
        by_cases Hif : sint.Z n < sint.Z (sl).len
        · have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z (sl).len := ⟨Hn, Hif⟩
          simp only [decide_eq_true Hif, decide_true, ↓reduceIte]
          wp_auto
          simp only [Hbnd, _root_.and_self, ↓reduceIte]
          have Hlt : sint.nat n < ps.length := by have := Hsll.1; word
          obtain ⟨p1, Hp1⟩ : ∃ p, ps[sint.nat n]? = some p := ⟨_, List.getElem?_eq_getElem Hlt⟩
          wp_apply wp_load_slice_index sl (sint.Z n) ps DFrac.discard p1 Hn $$ [] as -
          · iframe Hs2; ipureintro; exact Hp1
          ihave #Hop := reqOpsRoC_lookup ps cs _ p1 Hp1 $$ Hs3
          icases Hop with ⟨%cop, #Hop⟩
          (try wp_auto)
          wp_apply (size_at wp_Size pbReqOpC hReqOp etcdserverpb.RequestOp.ty rfl p1 cop (reqOpRoC p1 cop) .rfl) $$ [$Hpb $Hop] as %n3 -
          wp_for_post
          iframe
          iexists n + W64 1, _, p1
          iframe
          ipureintro; word
        rw [decide_eq_false Hif]
        simp only [false_neq_true, decide_false, Bool.false_eq_true, decide_true, ↓reduceIte]
        wp_auto
        ihave #HrcE : iprop(∃ rc : TxnReqC, txnReqRoC l' rc) $$ []
        · iexists cq; iexact Hrc
        wp_apply (wp_NewTxn l' tm) $$ [$Hrt $HrcE] as %ts #Hts
        iunfold txn.stringerOk at Hts
        icases Hts with ⟨%si, %Hsi, #Hts⟩
        simp only [interface.mkOk, GoInterface.ok.injEq] at Hsi
        subst Hsi
        (try wp_auto)
        wp_apply Hts as %s1 -
        simp only [hl, decide_false]
        wp_auto
        wp_apply (size_at wp_Size pbTxnRespC hTxnResp etcdserverpb.TxnResponse.ty rfl l c (txnRespRoC l c) .rfl) $$ [$Hpb $Hc] as %n2 -
        wp_join_done
  · -- any other type
    wp_auto
    simp only [h1, ite_false, decide_false]
    wp_auto
    simp only [h2, ite_false, decide_false]
    wp_auto
    simp only [h3, ite_false, decide_false]
    wp_auto
    simp only [h4, ite_false, decide_false]
    wp_auto
    wp_join_done

end proof

end EtcdGrove
end Perennial
