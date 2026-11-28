/-
**The trace a derived context carries** (M2's freeze repair, 2026-10-28, `notes/m2-plan.md`): the
auto-compactor's context, `WithCancel(Background())`, carries no trace, which `EtcdServer.Compact`'s
`traceutil.EnsureTrace` needs. A module of its own: it imports Perennial's context proofs, which
`Defs.lean`'s importers need not rebuild for. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.ReqKeys
public import Proof.context.LibKeys
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Perennial.Proof.context.Results
public import Spec.context.WithCancelBackground
public import Proof.go_opentelemetry_io.otel.trace.SpanCtxLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **A `*cancelCtx` child of `context.Background()` carries no trace** (M2's freeze repair,
`notes/m2-plan.md`): its `Value(TraceKey{})` is not `&cancelCtxKey`, so `cancelCtx.Value` asks its
parent (`value(c.Context, key)`), `Background()`, whose `Value` returns `nil`. From the parent field
(`ctxField c ↦□ Background()`, which Perennial's `WithCancel` spec does not export: this lemma
unfolds Perennial's context code, pending the law that a derived context's `Value` delegates to its
parent, `notes/perennial-changes.md`). -/
theorem traceutil.ctxTraceIs_cancelCtx_background (c : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxField c ↦□ (interface.ok _root_.Perennial.context.backgroundCtxVal : GoInterface) ⊢
      traceutil.ctxTraceIs (GF := GF)
        (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) none := by
  iintro ⟨#Hpkg, #Hf⟩
  iunfold traceutil.ctxTraceIs
  imodintro
  iintro %Φ HΦ
  wp_method_call
  wp_auto
  wp_func_call
  wp_auto
  ihave Hinv : iprop(c_ptr ↦ (GoInterface.ok _root_.Perennial.context.backgroundCtxVal) ∗
      key_ptr ↦ traceutil.traceKeyVal) $$ [c key]
  · iframe
  wp_for Hinv
  icases Hinv with ⟨c, key⟩
  wp_auto
  wp_for_post
  iapply HΦ
  ipureintro; left; rfl

/-- **`WithCancel(Background())`, carrying no trace** (M2's freeze repair): `context.WithCancelBackground`'s
statement (`Spec/context/WithCancelBackground.lean`) but for its `context.bgCancelChild` conjunct (k8s 7f-4,
Addendum T-i; no caller of this lemma sends an HTTP request on the context), and `traceutil.ctxTraceIs ctx' none`, proved from
Perennial's `WithCancel` (`wp_WithCancel_gen`, whose post gives the new context's parent field) and
`ctxTraceIs_cancelCtx_background`, and (R8, 2026-11-07) no span either (`trace.spanCtxOk`,
`trace.spanCtxOk_cancelCtx_background`: what `EtcdServer.Compact` takes); the auto-compactor's constructors use it in place of
`context.WithCancelBackground.wp_proof` (a trust-boundary axiom when this lemma was written, proved the same
way since k8s 7f-4's Addendum T-i). (Sweep repairs 1, B2) Its start time too
(`context.startTimeOk`: `nil`, by Perennial's `ctxValueFrom`). (prove-ps2-srvgoroutines, 2026-11-24) And its
values from `Background()`'s (`ctxValueFrom`), from which a deadline child's facts follow (the server's
`publishV3`, `srvLeadCheckOk`). -/
theorem traceutil.wp_WithCancelBackground_noTrace :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (Val (@! _root_.Perennial.context.WithCancel))
        (Val #(GoInterface.ok _root_.Perennial.context.backgroundCtxVal)))
    {{ (ctx' : GoInterfaceOk) (γ' : _root_.Perennial.context.ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        _root_.Perennial.context.cancelSpec cancel γ' iprop(True) ∗
        _root_.Perennial.context.isContext ctx'
          { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
        traceutil.ctxTraceIs ctx' none ∗ trace.spanCtxOk ctx' ∗ context.startTimeOk ctx' ∗
        context.libCtxOk ctx' ∗
        _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx' }} := by
  iintro %Φ #Hpkg HΦ
  ihave #Hcci := _root_.Perennial.context.isClosedchanInit_of_init $$ Hpkg
  iapply _root_.Perennial.context.wp_WithCancel_gen
      _root_.Perennial.context.backgroundCtxVal iprop(True) iprop(True)
      (fun c γ => by
        iintro %Φ ⟨#Hpkg, -, Hf, -⟩ HΦ
        iapply _root_.Perennial.context.wp_propagateCancel_background c $$ [$Hpkg $Hf] HΦ)
  · iframe #
    isplitl []
    · itrivial
    unfold _root_.Perennial.context.isParentCtx; ileft; ipureintro; exact Or.inl rfl
  inext
  iintro %c %γ %cancel ⟨#Hcancel, #Hc, #Hf⟩
  ihave #Hdl := _root_.Perennial.context.deadlineSpec_background (GF := GF)
  iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
  isplitl []
  · iexact Hcancel
  isplitl []
  · iapply _root_.Perennial.context.isContext_cancelCtx c γ iprop(True)
      _root_.Perennial.context.backgroundCtxVal _ rfl rfl
    iframe #
  isplitl []
  · iapply traceutil.ctxTraceIs_cancelCtx_background c
    iframe #
  isplitl []
  · iapply trace.spanCtxOk_cancelCtx_background c
    iframe #
  -- (sweep repairs 1, B2) its start time: `nil` (a child of `Background()`, Perennial's `ctxValue`)
  isplitl []
  · iapply startTimeOk_of_bgFrom
    iframe #
    iapply _root_.Perennial.context.ctxValueFrom_cancel c
    iexact Hf
  -- (premise-fixes-8) its library values: `nil`, as its start time's
  isplitl []
  · iapply context.libCtxOk_bgFrom
    iframe #
    iapply _root_.Perennial.context.ctxValueFrom_cancel c
    iexact Hf
  · iapply _root_.Perennial.context.ctxValueFrom_cancel c
    iexact Hf

/-- (pr-nocrash/etcd-22774) `TraceKey{}` is no `*int` key (as `restart1/Requests.lean`'s). -/
theorem traceutil.traceKeyVal_notIntPtr' : _root_.Perennial.context.notIntPtrKey traceutil.traceKeyVal := by
  intro ki h
  simp only [interface.mkOk, GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty
  simp

/-- (pr-nocrash/etcd-22774) **A child of `Background()` carries no trace** (`restart1/Requests.lean`'s
`traceutil.ctxTraceIs_bgFrom`, for the server's own proofs): its `Value(TraceKey{})` is
`Background()`'s, `nil`. -/
theorem traceutil.ctxTraceIs_bgFrom' (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ⊢
      traceutil.ctxTraceIs ctx none := by
  iintro ⟨#Hpkg, #Hf⟩
  ihave #Hv : _root_.Perennial.context.ctxValue ctx traceutil.traceKeyVal (· = interface.nil) $$ []
  · iunfold _root_.Perennial.context.ctxValueFrom at Hf
    iapply Hf
    · ipureintro; exact traceutil.traceKeyVal_notIntPtr'
    iapply _root_.Perennial.context.ctxValue_background
  iunfold traceutil.ctxTraceIs
  imodintro
  iintro %Φ HΦ
  wp_apply _root_.Perennial.context.ctxValue_Value ctx traceutil.traceKeyVal _ $$ [] as %w %Hw
  · iframe #
  iapply HΦ
  ipureintro; left; exact Hw

end lemmas

end EtcdGrove
end Perennial
