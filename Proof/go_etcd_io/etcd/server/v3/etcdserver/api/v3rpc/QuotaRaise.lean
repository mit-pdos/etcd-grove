/-
**The quota check's alarm and its error, for the handlers' proofs** (#89 piece G, 2026-12-24): `quotaRaiseOk` from the
server's proposal path (`EtcdServer.raftRequest`), at the reader slots a proposal takes and at any bundle holding them;
and what the refusal's error `ErrGRPCNoSpace` is to grpc and to a client.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__raftRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGetProp
public import Proof.context.ReqKeys

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The refusal's error**: one grpc's `status` accepts, with the no-space description, which is no
refusal after which the client's interceptor sends the call again. -/
theorem v3rpc.quotaErr_ok (e : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ⊢
      v3rpc.quotaErr (GoInterface.ok e) -∗
      go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok e) go_etcd_io.etcd.cache.v3.noSpaceDesc ∗ go_etcd_io.etcd.cache.v3.srvErrOk (GoInterface.ok e) ∗
        go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs (GoInterface.ok e) := by
  iintro #Hpkg #He
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, -, HiV, -, -, -, -, -, -, -, -, -, -, -, #Hd, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.interceptorVars at HiV
  icases HiV with ⟨#HnsV, -⟩
  iunfold v3rpc.quotaErr at He
  icases He with (%h | #Hv)
  · cases h
  ihave #Hdesc : go_etcd_io.etcd.cache.v3.descIs (GoInterface.ok e) go!"etcdserver: mvcc: database space exceeded" $$ []
  · iunfold txn.errVarIs at Hv
    icases Hv with ⟨%x, #Hx, %He⟩
    iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarDesc at Hd
    icases Hd with ⟨%y, #Hy, #Dy⟩
    icombine Hx Hy gives %h
    rw [He, h]; iexact Dy
  have hnot : ∀ ds : List GoString, go!"etcdserver: mvcc: database space exceeded" ∉ ds →
      (go_etcd_io.etcd.cache.v3.descIs (GF := GF) (GoInterface.ok e) go!"etcdserver: mvcc: database space exceeded" ⊢
        go_etcd_io.etcd.cache.v3.notDescIn ds (GoInterface.ok e)) := by
    intro ds hds
    iintro #H
    iunfold go_etcd_io.etcd.cache.v3.notDescIn
    isplitr
    · ipureintro; intro h; cases h
    iexists go!"etcdserver: mvcc: database space exceeded"
    iframe H
    ipureintro; exact hds
  isplitl []
  · unfold go_etcd_io.etcd.cache.v3.noSpaceDesc; iexact Hdesc
  isplitl []
  · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk
    iapply errVarIs_statusErrOk _ _ $$ HnsV Hv
  · iapply hnot go_etcd_io.etcd.cache.v3.refusalDescs (by decide) $$ Hdesc

/-- **The refusal's error has the caller's error outcome**, from the call's precondition. -/
theorem v3rpc.quotaErr_out {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec)
    (e : GoInterfaceOk) (md : GrpcMd) (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) :
    go_etcd_io.etcd.cache.v3.descIs (GF := GF) (GoInterface.ok e) go_etcd_io.etcd.cache.v3.noSpaceDesc ⊢
      Spec md m Φ Ψe -∗ handlerErrOut Ψe (GoInterface.ok e) := by
  iintro #Hd H
  unfold handlerErrOut
  iexists go_etcd_io.etcd.cache.v3.noSpaceDesc
  iframe Hd
  iintro -
  iapply hNS md m Φ Ψe $$ H

/-- **The raise at a bundle of reader slots** that holds those at which it is proved. -/
theorem v3rpc.quotaRaiseOk_frame (s : Loc) (S S' R : IProp GF) (h1 : S' ⊢ S ∗ R) (h2 : S ∗ R ⊢ S') :
    v3rpc.quotaRaiseOk s S ⊢ v3rpc.quotaRaiseOk s S' := by
  iintro #H
  iunfold v3rpc.quotaRaiseOk at H
  iunfold v3rpc.quotaRaiseOk
  icases H with ⟨%mid, #Hmid, #H⟩
  iexists mid
  iframe Hmid
  iintro !> %ci %cd %md #Hctx #Hrc #Hmd
  ihave #Hr := H $$ %ci %cd %md Hctx Hrc Hmd
  iunfold authRaftOk at Hr
  iunfold authRaftOk
  iintro %p !> %Φ ⟨HS, Hirr⟩ HΦ
  ihave ⟨HS, HR⟩ := h1 $$ HS
  wp_apply Hr $$ %p [HS Hirr] as %resp %err ⟨#He, Hout⟩
  · iframe
  iapply HΦ
  iframe He
  icases Hout with (⟨%h, %l, %hl, HS⟩ | ⟨%h, HS⟩)
  · ileft
    isplitr
    · ipureintro; exact h
    iexists l
    isplitr
    · ipureintro; exact hl
    iapply h2; iframe
  · iright
    isplitr
    · ipureintro; exact h
    iapply h2; iframe

/-- **The raise from the server's proposal path**, over the reader slots of one proposal. -/
theorem v3rpc.quotaRaiseOk_of_req (hRR : EtcdServer.raftRequest.spec (GF := GF) (hG := hG)) (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ □ (|==> idCred ρ.ids 1) ⊢
    v3rpc.quotaRaiseOk s iprop(srvLeadTimeReader s ∗ E.RD) := by
  iintro ⟨#Hpkg, #Hsrv, #Hid⟩
  ihave ⟨%mid, #Hmid⟩ : iprop(∃ mid : w64, srvMemberIDAddr s ↦□ mid) $$ []
  · ihave #Hreq := Hsrv
    iunfold isServerReqM at Hreq
    icases Hreq with ⟨⟨%v, #Hv⟩, -, -⟩
    iunfold srvReqFieldsAtM at Hv
    icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hmid, -⟩
    iexists v.memberID; iexact Hmid
  iunfold v3rpc.quotaRaiseOk
  iexists mid
  iframe Hmid
  iintro !> %ci %cd %md #Hctx #Hrc #Hmd
  ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave #Htok := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokR : □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md)) $$ []
  · iintro !> -; iexact Htok
  iunfold authRaftOk
  iintro %p !> %Φ ⟨⟨Hlt, HRD⟩, Hirr⟩ HΦ
  imod Hid with Hcred
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  iapply wp_fupd
  wp_apply hRR s E ρ ci cd (auth.mdTokenOf md) p (irrAlarm ⟨W32 1, W32 1, mid⟩) (fun _ _ => iprop(True)) iprop(True) []
    rfl (apply.irrDepthOk_of_txnW_none rfl) $$ [Hlt HRD Hcred Hirr] as %resp %err ⟨Hlt, HRD, Hres⟩
  · iframe Hsrv Hlt HRD Hcred Hctx Hlib HtokR Hspan Hst Hirr HF
    isplit
    · itrivial
    ihave #Hdz := disarmPropOk_alarm (GF := GF) ρ.kv ⟨W32 1, W32 1, mid⟩ (show (W32 1 : w32) ≠ W32 2 by decide)
    iapply reqPropOkMC_alarm _ _ _ _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) $$ Hdz
  imodintro
  iapply HΦ
  ihave HS : iprop(srvLeadTimeReader s ∗ E.RD) $$ [Hlt HRD]
  · iframe
  icases Hres with (⟨%Herr, %hm, %rq', %L, %Hwire, -, Hok, -⟩ | ⟨⟨%Hre, %Hne⟩, #HaE, -⟩)
  · subst err; subst rq'
    ihave ⟨%l, %hl⟩ := appliedOkM_alarm_resp ρ.kv.au E ρ (irrAlarm ⟨W32 1, W32 1, mid⟩) hm [] resp L
      (dispatchKind_irrAlarm _) $$ Hok
    isplitl []
    · iapply applyErrIs_nil
    ileft
    isplitr
    · ipureintro; rfl
    iexists l
    isplitr
    · ipureintro; exact hl
    iexact HS
  · iframe HaE
    iright
    isplitr
    · ipureintro; exact ⟨Hre, Hne⟩
    iexact HS

end lemmas

end EtcdGrove
end Perennial
