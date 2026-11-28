/-
Proof of the spec of the same name (unit P3b; etcd#21401, pr-nocrash follow-up 3: the request id's
child context, the logs after the handler). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newLogUnaryInterceptor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RequestID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.requestid.NewContext
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.requestLogFields
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryResponseStats
public import Spec.go_uber_org.zap.Logger__Core
public import Spec.go_uber_org.zap.Logger__Warn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.newLogUnaryInterceptor.wp_proof
    (wp_Logger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (wp_RequestID : EtcdServer.RequestID.spec (GF := GF) (hG := hG))
    (wp_NewContext : requestid.NewContext.spec (GF := GF) (hG := hG))
    (wp_Core : zap.Logger.Core.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_requestLogFields : v3rpc.requestLogFields.spec (GF := GF) (hG := hG))
    (wp_logResp : v3rpc.logUnaryResponseStats.spec (GF := GF) (hG := hG)) :
    v3rpc.newLogUnaryInterceptor.spec (GF := GF) (hG := hG) := by
  intro s lg wd g ρ Φg
  wp_start as ⟨#Hlg, #Hlgn, #Hwd, #Hg, #Hgen, #Hcred⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgn
  wp_pures
  wp_alloc_auto
  wp_pures
  wp_alloc_auto
  irename : (s_ptr ↦ s : IProp GF) => Hs
  ipersist Hs
  wp_auto
  iapply HΦ
  isplitr
  rotate_left
  · -- (2026-11-24) the closure is the function's code over `s_ptr`, which holds `s` for good
    unfold v3rpc.isLogUnaryIc
    iexists s_ptr
    iframe Hs
    ipureintro; rfl
  unfold v3rpc.logIcOk
  iintro !> %Q %Qr #HQ #Hlaws
  unfold srvInterceptorOkT
  iintro !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc - #Hinfo #HQr Hk
  iunfold srvInterceptorCall
  try wp_auto
  wp_apply wp_RequestID $$ [] as %x Hfresh
  · iframe #
  try wp_auto
  wp_apply wp_NewContext as %c ⟨%c', %vs, %Hc, #Hch⟩
  subst Hc
  try wp_auto
  wp_apply wp_Logger s lg $$ [HR] as ⟨-, HR⟩
  · iframe; iframe #
  try wp_auto
  wp_apply wp_Core $$ []
  · iframe #
  wp_method_call
  wp_call
  try wp_auto
  wp_apply time.wp_Now as %t0 -
  try wp_auto
  -- the handler, on the child context, with the id's token
  icases Hk with ⟨Hk, -⟩
  ihave #Hrc' := grpcRunCtxW_child ci c' x vs $$ Hch Hrc
  ihave #Hid := context.reqIdIs_reqIdChild ci c' x vs $$ Hch
  ihave #Hch2 := Hch
  iunfold context.reqIdChild at Hch2
  icases Hch2 with ⟨#Hmd, #Hctxf, -, -⟩
  ihave #Hctx' := Hctxf $$ Hctx
  ihave HT : reqIdTok (GF := GF) ρ c' $$ [Hfresh]
  · iunfold reqIdTok
    iexists x
    iframe Hid
    by_cases hx : x = W64 0
    · simp only [hx, decide_true, ↓reduceIte]
      iexact Hcred
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      iexact Hfresh
  ispecialize Hk $$ %c' %_ HR Hctx' Hrc' HT Hmd
  iunfold srvHandlerCall at Hk
  wp_bind (App (App (Val #h) _) _)
  iapply (wp_wand (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
    go_etcd_io.etcd.cache.v3.srvErrOk err ∗ srvLgReader s ∗ Qr resp ∗
      (srvLgReader s ∗ Qr resp -∗ Ψ v)))) $$ Hk
  iintro %v ⟨%resp, %err, %Hv, -, HR, HQr', HΨ⟩
  subst Hv
  try wp_auto
  wp_apply time.wp_Since as %dur -
  try wp_auto
  wp_if_destruct
  · -- a slow call: its request's fields and the response, at `Warn`
    try wp_auto
    wp_apply wp_requestLogFields $$ [] as %fsl ⟨%fs, Hsl, Hcap⟩
    · iframe #
      iapply HQ; iexact HQr
    try wp_auto
    wp_apply wp_logResp $$ [HQr' Hsl Hcap] as HQr'
    · iframe #
      iframe
      isplitl []
      · iintro !> %m %sl %Φ' HΦ'
        wp_apply wp_Warn $$ []
        · iframe #
        iexact HΦ'
      iapply context.reqIdOk_of_is c' x $$ Hid
    try wp_auto
    iapply HΨ
    iframe
  · try wp_auto
    iapply HΨ
    iframe

end proof

end EtcdGrove
end Perennial
