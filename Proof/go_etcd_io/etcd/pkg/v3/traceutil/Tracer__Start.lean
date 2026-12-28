/-
The trust boundary: `traceutil.Tracer.Start`, on otel's no-op tracer (the one `traceutil.Tracer` holds:
its initializer's, and the variable is read-only for good), as the axiom `traceutil.Tracer.Start.implOk` over
the `opaque` body of `noop.Tracer.Start` (goose `trusted`, `TrustedCode/go_opentelemetry_io/otel/trace/noop.lean`;
#94 batch S, helper ctx, 2026-12-16: until then the axiom `traceutil.Tracer.Start.wp_proof` over the method
of any tracer), with a witness; the spec is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Tracer__Start

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `traceutil.Tracer.Start.spec` of the body `impl` of `noop.Tracer.Start` (applied to the receiver `t`, a
`noop.Tracer`) in place of the table entry. -/
abbrev traceutil.Tracer.Start.implSpec (impl : val) : Prop :=
  ∀ (t : go_opentelemetry_io.otel.trace.noop.Tracer) (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (name : GoString)
    (opts : GoSlice),
  {{ (mvcc.txnCtx ctx cd ∨ srvCtxWeak ctx cd) ∗ trace.spanValOk ctx }}
    (App (App (App (App (Val impl) (Val #t)) (Val #(GoInterface.ok ctx))) (Val #name)) (Val #opts))
  {{ (ctx' : GoInterfaceOk) (sp : GoInterface), RET (PairV #(GoInterface.ok ctx') #sp);
      (∃ vs : GMap GoInterface GoInterface,
        □ (mvcc.txnCtx ctx cd -∗ mvcc.txnCtx ctx' { cd with Values := vs }) ∗
        (context.isContext ctx cd -∗ context.isContext ctx' { cd with Values := vs })) ∗
      □ (srvCtxWeak ctx cd -∗ srvCtxWeak ctx' cd) ∗
      □ (∀ o : Option Loc, traceutil.ctxTraceIs ctx o -∗ traceutil.ctxTraceIs ctx' o) ∗
      □ (∀ md, metadata.ctxInMD ctx md -∗ metadata.ctxInMD ctx' md) ∗
      trace.isSpan sp ∗ □ (trace.spanCtxOk ctx -∗ trace.spanCtxOk ctx') ∗
      □ (context.startTimeOk ctx -∗ context.startTimeOk ctx') ∗
      □ (context.libCtxOk ctx -∗ context.libCtxOk ctx') ∗
      □ (http.netCtxOkC ctx -∗ http.netCtxOkC ctx') ∗
      □ (v3rpc.ctxCauseOk ctx -∗ v3rpc.ctxCauseOk ctx') }}

end stmt

section models
variable [GooseExts] [GoGlobalContext]

/-- **A model of `go_opentelemetry_io.otel.trace.noop.Tracer.Start.impl`**: it returns `ctx` itself and a no-op `Span{}` (as a
`trace.Span`). -/
def traceutil.Tracer.Start.model : val :=
  LamV "r" (Lam "ctx" (Lam "name" (Lam "opts"
    (Pair (Var "ctx")
      (Val #(interface.mkOk go_opentelemetry_io.otel.trace.noop.Span.ty #(zero_val go_opentelemetry_io.otel.trace.noop.Span) : GoInterface))))))

end models

section axiom_
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- (TRUSTED) **`noop.Tracer.Start(ctx, name, opts...)`** (#94 batch S, helper ctx, 2026-12-16; until then the
axiom `traceutil.Tracer.Start.wp_proof`, the same triple of the `Start` method of any tracer the variable held):
the claim made about the `opaque` body of otel's no-op `Tracer.Start` (`go_opentelemetry_io.otel.trace.noop.Tracer.Start.impl`), see
the spec's docstring (`Spec/go_etcd_io/etcd/pkg/v3/traceutil/Tracer__Start.lean`) for why it is faithful.
Go (otel v1.47.0 `trace/noop/noop.go:54-73`): it returns `ctx` and `ctx`'s own span (not recording, with a
span context), or `trace.ContextWithSpan(ctx, s)` (`context.WithValue(ctx, currentSpanKey, s)`,
`trace/context.go:13-15`) and `s`, a no-op `Span` (`Span{sc: sc}` or `noopSpanInstance`):
`examples/premisefix/tracerctx`, `TestNoopStartLink`. That the tracer is the no-op one is etcd's
`EnableDistributedTracing = false` (only `embed`'s `config_tracing.go:86` calls `traceutil.Init`, when it is set):
the programs of `examples/lib/etcdstart` leave it at its zero value in their `config.ServerConfig` literals
(`common.go:88`, `auth.go:24`), and for etcd's `main` it is a theorem from `Deployment.WellFormed`, whose
`ServerCfg` has no tracing setting (`memberArgs_startMore`'s `noTracing`: no `--enable-distributed-tracing`
among `mainArgs`). Witness:
`traceutil.Tracer.Start.implOk_witness` (the model returns `ctx` and a no-op `Span{}`). -/
axiom traceutil.Tracer.Start.implOk [_root_.Perennial.context.Assumptions]
    [_root_.Perennial.go_opentelemetry_io.otel.trace.noop.Assumptions] :
    traceutil.Tracer.Start.implSpec (GF := GF) (hG := hG) go_opentelemetry_io.otel.trace.noop.Tracer.Start.impl

/-- **A model of `go_opentelemetry_io.otel.trace.noop.Tracer.Start.impl`**: it returns `ctx` itself and a no-op `Span{}`; it
has `traceutil.Tracer.Start.implSpec` in every semantics instance (the context facts are `ctx`'s, the no-op
`Span`'s six methods are translated, empty or `return false`), so interpreting the `opaque` as it turns
`traceutil.Tracer.Start.implOk` into this theorem. -/
theorem traceutil.Tracer.Start.implOk_witness [_root_.Perennial.context.Assumptions]
    [_root_.Perennial.go_opentelemetry_io.otel.trace.noop.Assumptions] :
    traceutil.Tracer.Start.implSpec (GF := GF) (hG := hG)
      traceutil.Tracer.Start.model := by
  intro t ctx cd name opts
  unfold traceutil.Tracer.Start.model
  wp_start as -
  try wp_auto
  iapply HΦ
  isplitl []
  · iexists cd.Values
    isplitl []
    · imodintro; iintro H; iexact H
    · iintro H; iexact H
  isplitl []
  · imodintro; iintro H; iexact H
  isplitl []
  · imodintro; iintro %o H; iexact H
  isplitl []
  · imodintro; iintro %md H; iexact H
  isplitl []
  · iapply trace.isSpan_of_raw
    unfold trace.isSpanRaw
    iexists _
    isplitl []
    · ipureintro; rfl
    isplitl []
    · imodintro; iintro %o !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"End")]
      wp_auto
      iapply HΦ'; itrivial
    isplitl []
    · imodintro; iintro %n %o !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"AddEvent")]
      wp_auto
      iapply HΦ'; itrivial
    isplitl []
    · imodintro; iintro %e %o !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"RecordError")]
      wp_auto
      iapply HΦ'; itrivial
    isplitl []
    · imodintro; iintro !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"IsRecording")]
      wp_auto
      iapply HΦ'; itrivial
    isplitl []
    · imodintro; iintro %kv !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"SetAttributes")]
      wp_auto
      iapply HΦ'; itrivial
    · imodintro; iintro %c %d !> %Φ' - HΦ'
      dsimp only
      rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Span.ty) (m := go!"SetStatus")]
      wp_auto
      iapply HΦ'; itrivial
  isplitl []
  · imodintro; iintro H; iexact H
  isplitl []
  · imodintro; iintro H; iexact H
  isplitl []
  · imodintro; iintro H; iexact H
  isplitl []
  · imodintro; iintro H; iexact H
  · imodintro; iintro H; iexact H

end axiom_

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `traceutil.Tracer.Start.spec` from the axiom on the body `noop.Assumptions` pins the no-op tracer's
`Start` to. -/
theorem traceutil.Tracer.Start.wp_proof [_root_.Perennial.context.Assumptions]
    [_root_.Perennial.go_opentelemetry_io.otel.trace.noop.Assumptions] :
    traceutil.Tracer.Start.spec (GF := GF) (hG := hG) := by
  intro t ctx cd name opts
  iintro %Φ ⟨-, Hpre⟩ HΦ
  rw [method_unfold (t := go_opentelemetry_io.otel.trace.noop.Tracer.ty) (m := go!"Start")]
  try wp_auto
  wp_apply (traceutil.Tracer.Start.implOk t ctx cd name opts) $$ Hpre as %c' %s Hpost
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
