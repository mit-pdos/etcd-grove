/-
**A gRPC run's context carries no trace** (pr-nocrash/etcd-22774, 2026-11-28). Lean-first.

Since etcd-io/etcd#22774 the server's request functions call `traceutil.EnsureTrace(ctx, ...)`, which
reads `ctx.Value(TraceKey{})` (`traceutil.ctxTraceIs ctx none`: no trace there). `TraceKey` is a type
of etcd's packages, at which grpc's run context holds nothing: a unary run's context (`grpcRunCtx`,
`v3rpc.ctxTraceIs_none_of_runCtx`, as `client.ctxTraceIs_none_of_runCtx`) and a stream handler's
(`grpcEtcdKeysC`, the chain form `srvStreamIs` carries through etcd's stream interceptor:
`v3rpc.ctxTraceIs_none_of_etcdKeysC`).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Proof.google_golang_org.grpc.InvGrpcStream

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- **A unary run's context carries no trace** (`grpcRunCtx`'s first part at `TraceKey{}`). -/
theorem v3rpc.ctxTraceIs_none_of_runCtx (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ traceutil.ctxTraceIs ci none := by
  iintro #H
  iunfold grpcRunCtx at H
  icases H with ⟨#H, -⟩
  unfold traceutil.ctxTraceIs
  iintro !> %Φ HΦ
  simp only [traceutil.traceKeyVal, go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
  iapply H
  · ipureintro
    exact ⟨go!"pkg/v3/traceutil.TraceKey", rfl⟩
  inext
  iapply HΦ
  ipureintro
  left; rfl

/-- **A stream handler's context carries no trace** (`grpcEtcdKeysC` at `TraceKey{}`). -/
theorem v3rpc.ctxTraceIs_none_of_etcdKeysC (ci : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ grpcEtcdKeysC ci ⊢ traceutil.ctxTraceIs ci none := by
  iintro ⟨#Hpkg, #H⟩
  ihave #Hw := grpcEtcdKeys_of_C ci $$ [$Hpkg $H]
  iunfold grpcEtcdKeys at Hw
  ihave #Hv := Hw $$ %(go!"go.etcd.io/etcd/pkg/v3/traceutil.TraceKey")
    %(#(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)) []
  · ipureintro
    exact ⟨go!"pkg/v3/traceutil.TraceKey", rfl⟩
  iunfold context.valueAt at Hv
  unfold traceutil.ctxTraceIs
  iintro !> %Φ HΦ
  simp only [traceutil.traceKeyVal, go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty]
  iapply Hv
  inext
  iintro %v %hv
  iapply HΦ
  ipureintro
  left; exact hv

end laws

end EtcdGrove
end Perennial
