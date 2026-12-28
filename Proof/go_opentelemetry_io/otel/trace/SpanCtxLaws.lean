/-
**The span a derived context carries** (2026-11-06, the fix of
`notes/axiom-review/otel-spanfromcontext-todo.md`): `trace.spanCtxOk` of `context.Background()`, of
a `*cancelCtx` child of it (`WithCancel(Background())`), and of a `context.WithValue` child, at a key
other than otel's, of a context that has it (from `context.WithValue`'s delegation to its parent).
The run contexts gRPC makes have it (`grpcRunCtx`, `spanCtxOk_of_runCtx`), and so do the contexts
`traceutil.Tracer.Start` returns (its spec). A `WithCancel`, `WithTimeout` or `WithDeadline` child has its
parent's (`trace.spanCtxOk_from`, `Proof/context/LibKeysChain.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Perennial.Proof.context.Results
public import Spec.context.WithValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_opentelemetry_io.otel

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **A context answering `nil` at `currentSpanKey` has a span-key fact.** -/
theorem trace.spanCtxOk_of_nil (ctx : GoInterfaceOk) :
    _root_.Perennial.context.ctxValue (GF := GF) ctx trace.spanKeyVal (· = GoInterface.nil) ⊢
      trace.spanCtxOk ctx := by
  iintro #H
  iunfold trace.spanCtxOk
  iexists (· = GoInterface.nil)
  isplitr
  · imodintro
    iintro %v %hv
    ileft; ipureintro; exact hv
  iexact H

/-- **`context.Background()` has no span**: its `Value` (promoted from `emptyCtx`) returns `nil`. -/
theorem trace.spanCtxOk_background :
    ⊢ trace.spanCtxOk (GF := GF) _root_.Perennial.context.backgroundCtxVal := by
  iapply trace.spanCtxOk_of_nil
  iapply _root_.Perennial.context.ctxValue_background

/-- **A `*cancelCtx` child of `context.Background()` has no span** (`WithCancel(Background())`):
`Background()`'s. -/
theorem trace.spanCtxOk_cancelCtx_background (c : Loc) :
    _root_.Perennial.context.ctxField c ↦□
        (interface.ok _root_.Perennial.context.backgroundCtxVal : GoInterface) ⊢
      trace.spanCtxOk (GF := GF)
        (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) := by
  iintro #Hf
  iapply trace.spanCtxOk_of_nil
  iapply _root_.Perennial.context.ctxValue_cancel c _root_.Perennial.context.backgroundCtxVal _ _ (by
    intro ki h
    simp only [trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at h
    subst h
    unfold trace.traceContextKeyType.ty; simp)
  iframe #
  iapply _root_.Perennial.context.ctxValue_background

/-- **A `valueCtx` child at a key other than otel's has its parent's span** (`context.WithValue`). -/
theorem trace.spanCtxOk_valueCtx (parent key c' : GoInterfaceOk) (v : GoInterface)
    (hkey : key.ty ≠ trace.traceContextKeyType.ty) :
    context.valueFromParent parent c' key v ∗
      trace.spanCtxOk (GF := GF) parent ⊢ trace.spanCtxOk (GF := GF) c' := by
  iintro ⟨#Hd, #Hp⟩
  iunfold trace.spanCtxOk at Hp
  icases Hp with ⟨%R, #HR, #Hv⟩
  iunfold trace.spanCtxOk
  iexists R
  isplitr
  · iexact HR
  iapply context.valueFromParent_ne parent c' key v _ _ (by
    intro k' hk'
    simp only [trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at hk'
    rw [← hk']
    exact fun h => hkey h.symm)
  iframe #

end lemmas

end EtcdGrove
end Perennial
