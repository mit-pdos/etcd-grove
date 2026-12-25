/-
Proof of `Spec/google_golang_org/grpc/KeepaliveParams.lean` over the model's body (`models/grpc/server.go:340`, grpc-go v1.84.0's; the logger's `Warning` is
a no-op in the model, `models/README.md`). (real start-up P11, 2026-12-25)
-/
module

public import Spec.google_golang_org.grpc.KeepaliveParams
public import GeneratedProof.google_golang_org.grpc.grpclog

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [grpclog_sem : google_golang_org.grpc.grpclog.Assumptions]

set_option hygiene false in
/-- The option, whatever `kp` holds by then: its closure sets `keepaliveParams`. -/
local macro "keepalive_option" : tactic => `(tactic| (
  ipersist kp
  wp_func_lits
  wp_func_call
  wp_call
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  unfold grpc.keepaliveOpt grpc.keepaliveSet
  first
    | rw [ite_eq_left ⟨by assumption, by assumption⟩]
    | rw [ite_eq_right (fun h => absurd h.2 (by assumption))]
    | rw [ite_eq_right (fun h => absurd h.1 (by assumption))]
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact «$r0»
  imodintro
  iintro %p %so %Ψ Hp HΨ
  wp_auto
  iapply HΨ $$ Hp))

set_option goose.wp.extras true in
theorem grpc.KeepaliveParams.wp_proof : grpc.KeepaliveParams.spec (GF := GF) (hG := hG) := by
  intro kp v
  wp_start as #Hmin
  iunfold grpc.keepaliveMinIs at Hmin
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, ⟨%lc, #Hlog⟩, -⟩
  iapply wp_fupd
  wp_auto
  wp_if_destruct
  · try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply (wp_slice_literal (l := _))
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      haveI : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u
          google_golang_org.grpc.grpclog.internal.DepthLoggerV2.underlying :=
        ⟨(go.underlying_unfold (t := google_golang_org.grpc.grpclog.DepthLoggerV2.ty)).trans
          (go.underlying_unfold (t := google_golang_org.grpc.grpclog.internal.DepthLoggerV2.ty))⟩
      have htest : google_golang_org.grpc.grpclog.DepthLoggerV2.ty ≤u go.GoType.InterfaceType _ := inferInstance
      wp_auto
      wp_method_call
      unfold google_golang_org.grpc.grpclog.componentData.Warning.impl
      wp_auto
      keepalive_option
    · keepalive_option
  · keepalive_option

end proof

end EtcdGrove
end Perennial
