/-
Proof of `Spec/google_golang_org/grpc/WithKeepaliveParams.lean` over the model's body (`models/grpc` keeps grpc-go
v1.84.0's; the logger's `Warningf` is a no-op in the model, `models/README.md`): a `Time` below
`internal.KeepaliveMinPingTime` (10 seconds) is logged and raised to it, and the closure sets
`copts.KeepaliveParams`. As `KeepaliveParams.lean`. (2026-12-28; until then an axiom)
-/
module

public import Spec.google_golang_org.grpc.WithKeepaliveParams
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
/-- The option, whatever `kp` holds by then: its closure sets `copts.KeepaliveParams`. -/
local macro "client_keepalive_option" : tactic => `(tactic| (
  ipersist kp
  wp_func_lits
  wp_func_call
  wp_call
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  unfold grpcDialOptIs dialOptFnOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact «$r0»
  imodintro
  iintro %p %dopt %Ψ Hp HΨ
  wp_auto
  iapply HΨ $$ Hp
  ipureintro
  simp [dialOptsKeep, dialOptsFrom, dialOptSets]))

set_option goose.wp.extras true in
/-- At run time (outside this proof): the HTTP/2 transport pings after `Time` without a read and, without an ACK
within `Timeout`, closes the connection with a connection error: every stream on it fails (`Unavailable`), which the
attempt's and the streams' axioms allow; keepalive never re-sends a request (D21j). -/
theorem grpc.WithKeepaliveParams.wp_proof : grpc.WithKeepaliveParams.spec (GF := GF) (hG := hG) := by
  intro kp
  wp_start
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, ⟨%lc, #Hlog⟩, -⟩
  ihave #Hint0 : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal $$ []
  · iPkgInit
  ihave #Hint : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hint0
  iunfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit at Hint
  icases Hint with ⟨-, -, -, -, -, #Hmin⟩
  iapply wp_fupd
  wp_auto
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
    unfold google_golang_org.grpc.grpclog.componentData.Warningf.impl
    wp_auto
    client_keepalive_option
  · client_keepalive_option

end proof

end EtcdGrove
end Perennial
