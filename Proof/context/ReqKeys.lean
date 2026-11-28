/-
**The request context's etcd keys** (sweep repairs 1, B2, 2026-11-08; `notes/axiom-review/valuestarttime.md`):
what a context answers at `traceutil.StartTimeKey{}`, the key `EtcdServer.raftRequest` reads the
request's start time under. Until B2 an axiom (`context.ValueStartTime`) claimed it of every
`isContext`, which is false: `context.WithValue(ctx, StartTimeKey{}, 42)` is an `isContext`, and a
user `Context` may panic in `Value`.

* `startTimeOk ctx` (persistent): `ctx.Value(StartTimeKey{})` returns `nil` or a `time.Time`.
  Its producers: a gRPC run's context (`startTimeOk_of_grpcRunCtx`: `Value` of an etcd-named key is
  `nil`), a context with Perennial's `ctxValue` at the key (`startTimeOk_of_ctxValue`), hence a
  child of `Background()` by `WithCancel` or the deadline constructors (`startTimeOk_of_bgFrom`),
  and `WithValue`'s `Value` wand (the server's `Put`/`Txn`, `authStore.WithRoot`).
* `keepAliveOk ctx` (persistent; sweep repairs 1, B2b): `ctx.Value(keepAliveCtxKey{})` returns `nil`
  or a `*context.Context`, what `client/v3`'s `lessor.keepAliveCtxCloser` compares. Until B2b an axiom
  (`context.ValueKeepAlive`) claimed it of every `isContext`. Its producer: `lessor.KeepAlive`'s
  `context.WithValue(ctx, keepAliveCtxKey{}, &ctx)` (`WithValue`'s `Value` wand at the key).
* (etcd#21401) `reqIdOk ctx` (persistent): `ctx.Value(requestid.requestIDKey{})` returns `nil` or a
  `uint64`, what `requestid.FromContext`'s `val.(uint64)` asserts (a panic otherwise); `reqIdIs ctx x`:
  and `FromContext` reads `x` (`reqIdOf`: `0` for `nil`). The key's type is unexported, so only
  `requestid.NewContext` stores under it, a `uint64` (D4). Producers as `startTimeOk`'s: a gRPC
  run's context (an etcd-named key: `nil`), Perennial's `ctxValue`, children of `Background()`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Code.go_etcd_io.etcd.client.v3
public import Code.go_etcd_io.etcd.server.v3.etcdserver.requestid
public import Proof.context.LibKeys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- The key `traceutil.StartTimeKey{}` as `ctx.Value` takes it (the empty struct, as `any`). -/
abbrev startTimeKeyAny : GoInterface :=
  interface.mkOk go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty
    #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey)

/-- What `raftRequest` accepts of `Value(StartTimeKey{})`: `nil` or a `time.Time`. -/
def startTimeRes (v : GoInterface) : Prop :=
  v = GoInterface.nil ∨ ∃ t : time.Time, v = interface.mkOk _root_.Perennial.time.Time.ty #t

/-- **`ctx`'s start time is a time** (persistent; see the file header). -/
def context.startTimeOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜startTimeRes v⌝ -∗ Φ #v) -∗
    WP (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #startTimeKeyAny)) {{ Φ }})

instance context.startTimeOk_persistent (ctx : GoInterfaceOk) :
    Persistent (context.startTimeOk (GF := GF) ctx) := by
  unfold context.startTimeOk; infer_instance

theorem startTimeKeyAny_notIntPtr : context.notIntPtrKey startTimeKeyAny := by
  intro ki h
  simp only [interface.mkOk, GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty
  simp

/-- A gRPC run's context answers `nil` (an etcd-named key). -/
theorem startTimeOk_of_grpcRunCtx (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ context.startTimeOk ci := by
  iintro #Hg
  unfold context.startTimeOk
  imodintro
  iintro %Φ HΦ
  iunfold grpcRunCtx at Hg
  icases Hg with ⟨#Hg, -⟩
  have hk : startTimeKeyAny = interface.mkOk
      (go.GoType.Named go!"go.etcd.io/etcd/pkg/v3/traceutil.StartTimeKey" [])
      #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey) := by
    unfold startTimeKeyAny go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty; rfl
  rw [hk]
  iapply Hg
  · ipureintro; unfold etcdPkgPrefix; decide
  inext
  iapply HΦ
  ipureintro; left; rfl

/-- A context with Perennial's `ctxValue` at the key answers as it says. -/
theorem startTimeOk_of_ctxValue (ctx : GoInterfaceOk) (R : GoInterface → Prop)
    (hR : ∀ v, R v → startTimeRes v) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.ctxValue ctx startTimeKeyAny R ⊢
      context.startTimeOk ctx := by
  iintro ⟨#Hpkg, #Hv⟩
  unfold context.startTimeOk
  imodintro
  iintro %Φ HΦ
  iapply context.ctxValue_Value ctx startTimeKeyAny R $$ [] [HΦ]
  · iframe #
  inext
  iintro %v %hv
  iapply HΦ; ipureintro; exact hR v hv

/-- A child of `Background()` (`ctxValueFrom backgroundCtxVal`: `WithCancel`, the deadline
constructors) answers `nil`. -/
theorem startTimeOk_of_bgFrom (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      context.ctxValueFrom context.backgroundCtxVal ctx ⊢ context.startTimeOk ctx := by
  iintro ⟨#Hpkg, #Hf⟩
  ihave #Hb := context.ctxValue_background (GF := GF) startTimeKeyAny
  unfold context.ctxValueFrom
  iapply startTimeOk_of_ctxValue ctx (· = GoInterface.nil) (fun v h => Or.inl h)
  iframe #
  iapply Hf
  · ipureintro; exact startTimeKeyAny_notIntPtr
  iexact Hb

/-- The key `keepAliveCtxKey{}` as `ctx.Value` takes it (the empty struct, as `any`). -/
abbrev keepAliveKeyAny : GoInterface :=
  interface.mkOk go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty
    #(zero_val go_etcd_io.etcd.client.v3.keepAliveCtxKey)

/-- What `keepAliveCtxCloser` accepts of `Value(keepAliveCtxKey{})`: `nil` or a `*context.Context`. -/
def keepAliveRes (v : GoInterface) : Prop :=
  v = GoInterface.nil ∨
    ∃ p : Loc, v = interface.mkOk (go.GoType.PointerType _root_.Perennial.context.Context.ty) #p

/-- **`ctx`'s keep-alive key answers a context pointer** (persistent; see the file header). -/
def context.keepAliveOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜keepAliveRes v⌝ -∗ Φ #v) -∗
    WP (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #keepAliveKeyAny)) {{ Φ }})

instance context.keepAliveOk_persistent (ctx : GoInterfaceOk) :
    Persistent (context.keepAliveOk (GF := GF) ctx) := by
  unfold context.keepAliveOk; infer_instance

/-- A context whose request id is `x` has one. -/
theorem context.reqIdOk_of_is (ctx : GoInterfaceOk) (x : w64) :
    context.reqIdIs (GF := GF) ctx x ⊢ context.reqIdOk ctx := by
  unfold context.reqIdIs context.reqIdOk
  exact context.valueAt_mono ctx _ _ _ (fun v h => reqIdOf_res v x h)

/-- A context answering as `ctx` at the key has `ctx`'s request id. -/
theorem context.reqIdOk_from (ctx ctx' : GoInterfaceOk) :
    context.reqIdFrom (GF := GF) ctx ctx' ⊢ context.reqIdOk ctx -∗ context.reqIdOk ctx' := by
  iintro #Hf #H
  iunfold context.reqIdFrom at Hf
  iunfold context.reqIdOk at H
  iunfold context.reqIdOk
  iapply Hf $$ H

theorem context.reqIdIs_from (ctx ctx' : GoInterfaceOk) (x : w64) :
    context.reqIdFrom (GF := GF) ctx ctx' ⊢ context.reqIdIs ctx x -∗ context.reqIdIs ctx' x := by
  iintro #Hf #H
  iunfold context.reqIdFrom at Hf
  iunfold context.reqIdIs at H
  iunfold context.reqIdIs
  iapply Hf $$ H

/-- The identity carries the request id. -/
theorem context.reqIdFrom_refl (ctx : GoInterfaceOk) : ⊢ context.reqIdFrom (GF := GF) ctx ctx := by
  iunfold context.reqIdFrom
  iintro !> %R #H
  iexact H

theorem requestIdKeyAny_notIntPtr : context.notIntPtrKey requestIdKeyAny := by
  intro ki h
  simp only [interface.mkOk, GoInterface.ok.injEq] at h
  subst h
  unfold go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty
  simp

/-- A gRPC run's context answers `nil` (an etcd-named key): request id `0`. -/
theorem reqIdIs_of_grpcRunCtx (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ context.reqIdIs ci (W64 0) := by
  iintro #Hg
  unfold context.reqIdIs context.valueAt
  imodintro
  iintro %Φ HΦ
  iunfold grpcRunCtx at Hg
  icases Hg with ⟨#Hg, -⟩
  have hk : requestIdKeyAny = interface.mkOk
      (go.GoType.Named go!"go.etcd.io/etcd/server/v3/etcdserver/requestid.requestIDKey" [])
      #(zero_val go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey) := by
    unfold requestIdKeyAny go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty; rfl
  rw [hk]
  iapply Hg
  · ipureintro; unfold etcdPkgPrefix; decide
  inext
  iapply HΦ
  ipureintro; left; exact ⟨rfl, rfl⟩

/-- A gRPC run's context has a request id (`0`). -/
theorem reqIdOk_of_runCtx (ci : GoInterfaceOk) :
    grpcRunCtx (GF := GF) ci ⊢ context.reqIdOk ci := by
  iintro #Hg
  iapply context.reqIdOk_of_is ci (W64 0)
  iapply reqIdIs_of_grpcRunCtx ci $$ Hg

/-- A context with Perennial's `ctxValue` at the key answers as it says. -/
theorem reqIdIs_of_ctxValue (ctx : GoInterfaceOk) (R : GoInterface → Prop) (x : w64)
    (hR : ∀ v, R v → reqIdOf v x) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.ctxValue ctx requestIdKeyAny R ⊢
      context.reqIdIs ctx x := by
  iintro ⟨#Hpkg, #Hv⟩
  unfold context.reqIdIs context.valueAt
  imodintro
  iintro %Φ HΦ
  iapply context.ctxValue_Value ctx requestIdKeyAny R $$ [] [HΦ]
  · iframe #
  inext
  iintro %v %hv
  iapply HΦ; ipureintro; exact hR v hv

/-- A child of `Background()` answers `nil`: request id `0`. -/
theorem reqIdIs_of_bgFrom (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      context.ctxValueFrom context.backgroundCtxVal ctx ⊢ context.reqIdIs ctx (W64 0) := by
  iintro ⟨#Hpkg, #Hf⟩
  ihave #Hb := context.ctxValue_background (GF := GF) requestIdKeyAny
  unfold context.ctxValueFrom
  iapply reqIdIs_of_ctxValue ctx (· = GoInterface.nil) (W64 0) (fun v h => Or.inl ⟨h, rfl⟩)
  iframe #
  iapply Hf
  · ipureintro; exact requestIdKeyAny_notIntPtr
  iexact Hb

/-- **A `WithValue` child at another key type answers the request id's key as its parent**
(`WithValue`'s `Value` wand). -/
theorem context.reqIdFrom_of_valueWand (parent c' key : GoInterfaceOk) (v : GoInterface)
    (hk : go_etcd_io.etcd.server.v3.etcdserver.requestid.requestIDKey.ty ≠ key.ty) :
    (□ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          ⌜k = GoInterface.ok key → R v⌝ -∗
          (⌜k ≠ GoInterface.ok key⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }})) ⊢
      context.reqIdFrom (GF := GF) parent c' := by
  iintro #Hw
  iunfold context.reqIdFrom
  iintro !> %R #Hp
  iapply (context.valueAt_of_valueWand parent c' key v requestIdKeyAny R
    (by
      intro k' h
      simp only [requestIdKeyAny, interface.mkOk, GoInterface.ok.injEq] at h
      subst h
      exact hk)) $$ Hw Hp

/-- A child of `Background()` has a request id (`0`). -/
theorem reqIdOk_of_bgFrom (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      context.ctxValueFrom context.backgroundCtxVal ctx ⊢ context.reqIdOk ctx := by
  iintro ⟨#Hpkg, #Hf⟩
  iapply context.reqIdOk_of_is ctx (W64 0)
  iapply reqIdIs_of_bgFrom ctx
  iframe #

end defs

end EtcdGrove
end Perennial
