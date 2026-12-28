/-
Proof of the spec of the same name (unit P3b). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.newLogUnaryInterceptor
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.logUnaryRequestStats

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
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem v3rpc.newLogUnaryInterceptor.wp_proof
    (wp_Logger : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (wp_log : v3rpc.logUnaryRequestStats.spec (GF := GF) (hG := hG)) :
    v3rpc.newLogUnaryInterceptor.spec (GF := GF) (hG := hG) := by
  intro s lg wd
  wp_start as ⟨#Hlg, #Hlgn, #Hwd⟩
  imod machineClockLb_min with #Hmclk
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
  · isplitr
    rotate_left
    · -- (2026-11-24) the closure is the function's code over `s_ptr`, which holds `s` for good
      unfold v3rpc.isLogUnaryIc
      iexists s_ptr
      iframe Hs
      ipureintro; rfl
    · unfold srvInterceptorNR
      iintro !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #- #HQ Hk
      iunfold srvInterceptorCall
      wp_auto
      wp_apply wp_with_defer as %defer defer
      wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
      icases Hk with ⟨Hk, -⟩
      iunfold srvHandlerCall at Hk
      wp_bind (App (App (Val #h) _) _)
      ispecialize Hk $$ HR
      iapply (wp_wand (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
        go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ srvLgReader s ∗ (srvLgReader s -∗ Ψ v)))) $$ Hk
      iintro %v ⟨%resp, %err, %Hv, -, #Hlr, HR, HΨ⟩
      subst Hv
      wp_auto
      wp_apply wp_Logger s lg $$ [HR] as ⟨-, HR⟩
      · iframe; iframe #
      wp_if_destruct
      · exact absurd rfl Hlgnn
      ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
      iunfold context.libCtxOk at Hlib
      icases Hlib with ⟨-, -, #Hpeer, -⟩
      iunfold v3rpc.learnerReqOk at HQ
      icases HQ with ⟨-, -, #Hlq⟩
      wp_apply wp_log $$ []
      · iframe #
      iapply HΨ
      iexact HR
  · unfold srvInterceptorOk
    iintro !> %ci %cd %req %info %h %Ψ HR #Hctx #Hrc #Hinfo #- #HQ Hk
    iunfold srvInterceptorCall
    wp_auto
    wp_apply wp_with_defer as %defer defer
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
    icases Hk with ⟨Hk, -⟩
    iunfold srvHandlerCall at Hk
    wp_bind (App (App (Val #h) _) _)
    ispecialize Hk $$ HR
    iapply (wp_wand (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
      go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ srvLgReader s ∗ (srvLgReader s -∗ Ψ v)))) $$ Hk
    iintro %v ⟨%resp, %err, %Hv, -, #Hlr, HR, HΨ⟩
    subst Hv
    wp_auto
    wp_apply wp_Logger s lg $$ [HR] as ⟨-, HR⟩
    · iframe; iframe #
    wp_if_destruct
    · exact absurd rfl Hlgnn
    ihave #Hlib := libCtxOk_of_runCtx ci $$ Hrc
    iunfold context.libCtxOk at Hlib
    icases Hlib with ⟨-, -, #Hpeer, -⟩
    iunfold v3rpc.learnerReqOk at HQ
    icases HQ with ⟨-, -, #Hlq⟩
    wp_apply wp_log $$ []
    · iframe #
    iapply HΨ
    iexact HR

end proof

end EtcdGrove
end Perennial
