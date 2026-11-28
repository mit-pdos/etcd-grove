/-
**grpc's outgoing metadata, in the chain form** (premise-fixes-8, part C1, 2026-11-11; the Scope's
C.1, decision D3). Lean-first.

premise-fixes-7's `metadata.outgoingCtxOk ctx` (`LibKeys.lean`) is a WP fact about `ctx.Value`.
It does not cross `context.WithCancel`: Go's `value()` walks a `*cancelCtx`'s parent chain without
calling the parent's `Value`, so a WP fact of the parent says nothing of the child. Perennial's
`ctxValue` (`Perennial/Proof/context/CtxValue.lean`) is the chain form, which `WithCancel` and the
deadline constructors carry (`ctxValueFrom`). Client-side contexts pass through those constructors
before grpc reads them (`NewSession`, `Election.Observe`, the lessor, the watcher, the leasing
`KV`), so the facts the client's contracts carry are in that form:

* `metadata.outMD ctx md` (persistent; errdesc stage 1, 2026-11-20): `ctx`'s outgoing metadata is `md`,
  as Perennial's chain says; `metadata.outgoingCtxOkC ctx`: some `md`.
* `context.libCtxOkC ctx`, `trace.spanCtxOkC ctx` (persistent; k8s 7f-4, T-a): the chain form of
  `context.libCtxOk`'s facts at grpc's keys and of `trace.spanCtxOk`, which grpc's model gives of a
  stream's run context (`srvRawStreamIs`), so that a `WithCancel` child of it has them.

Laws (all proved): `Background()`, `TODO()` (`_background`, `_todo`); a child by `WithCancel`/the
deadline constructors (`_from`); a `valueCtx` at another key (`_valueCtx`) or at grpc's own key
holding a `rawMD` grpc made (`_ownKey`); a context of a type `value()` does not special-case, from
the WP form (`_raw`: k8s's `channelContext`, etcd's `valCtx`); and back to the WP form
(`outgoingCtxOk_of_C`), which the readers take (D3).
-/
module

public import Proof.context.LibKeys
public import GeneratedProof.go_etcd_io.etcd.client.v3

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **clientv3's `channelKeyContextKey{}`** as `ctx.Value` takes it (the empty struct, as `any`;
etcd-io/etcd#21765, the context-keyed channel pool: `channelKeyFromContext` reads it). -/
abbrev clientv3.chanKeyAny : GoInterface :=
  interface.mkOk go_etcd_io.etcd.client.v3.channelKeyContextKey.ty
    #(zero_val go_etcd_io.etcd.client.v3.channelKeyContextKey)

/-- **`ctx` selects no channel of clientv3's pool** (persistent; etcd-io/etcd#21765): as Perennial's
chain says, `ctx.Value(channelKeyContextKey{})` returns `nil`, so `channelKeyForRequest` picks the
client's default channel (`Client.connectionForContext`). No context of this repository carries a
channel key (nothing calls `clientv3.WithChannelKey`): `Background()`, `TODO()`, their children by
`WithCancel` and the deadline constructors, and `valueCtx`s at other keys answer `nil` there. -/
def clientv3.noChanKey (ctx : GoInterfaceOk) : IProp GF :=
  _root_.Perennial.context.ctxValue ctx clientv3.chanKeyAny (· = GoInterface.nil)

instance clientv3.noChanKey_persistent (ctx : GoInterfaceOk) :
    Persistent (clientv3.noChanKey (GF := GF) ctx) := by
  unfold clientv3.noChanKey; infer_instance

/-- **`ctx`'s outgoing metadata is `md`** (persistent, per heap; errdesc stage 1, 2026-11-20: until then
the pure `metadata.outgoingOf ctx`): as Perennial's chain says (`context.ctxValue`),
`ctx.Value(mdOutgoingKey{})` and `context.value(ctx, mdOutgoingKey{})` return one value `v`, which
holds `md` (`outgoingHeld`: not a `rawMD` and `none`, or a `rawMD` grpc made with view `f` and
`some f`). SpecPlan's `outMD` (with `none` for no metadata). No law concludes a pure fact from it (no
agreement of two `md`s for one context); a spec that relates a context's metadata to something takes
the `md` as a parameter, with `outMD ctx md` in its precondition (`notes/errdesc-ghost-plan.md`).
(etcd-io/etcd#21765, 2026-11-27) And `ctx` selects no channel of clientv3's pool (`clientv3.noChanKey`):
every context a client call takes has outgoing metadata, so the fact rides with it to
`Client.connectionForContext`, which routes the KV stub's calls by it. -/
def metadata.outMD (ctx : GoInterfaceOk) (md : Option (GoString → Option (List GoString))) :
    IProp GF :=
  iprop(∃ v : GoInterface,
    _root_.Perennial.context.ctxValue ctx metadata.mdOutgoingKeyAny (· = v) ∗
    metadata.outgoingHeld v md ∗ clientv3.noChanKey ctx)

instance metadata.outMD_persistent (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    Persistent (metadata.outMD (GF := GF) ctx md) := by
  unfold metadata.outMD; infer_instance

/-- **`ctx`'s outgoing metadata is grpc's, as Perennial's chain says** (persistent): some `md`
(`outMD`). Carried by `WithCancel` and the deadline constructors (`ctxValueFrom`) and by a `valueCtx`
at another key. -/
def metadata.outgoingCtxOkC (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ md : Option (GoString → Option (List GoString)), metadata.outMD ctx md)

instance metadata.outgoingCtxOkC_persistent (ctx : GoInterfaceOk) :
    Persistent (metadata.outgoingCtxOkC (GF := GF) ctx) := by
  unfold metadata.outgoingCtxOkC; infer_instance

/-- **`ctx`'s library values, as Perennial's chain says** (persistent; k8s 7f-4, T-a): the facts of
`context.libCtxOk` at grpc's keys (`mdIncomingKey{}`: one value, which `FromIncomingContext`
accepts; `mdOutgoingKey{}`: `outgoingCtxOkC`; `peerKey{}`: a value `peer.FromContext`'s callers
accept; otel's `currentSpanKey`: a value `SpanFromContext`'s callers accept, `trace.spanRes`; k8s
7f-4 Revision 1, M1), with `context.value`'s chain (`ctxValue`) in place of the WP form, so that
`WithCancel` and the deadline constructors carry them (`ctxValueFrom`, `context.libCtxOkC_from`):
the chain form of all four parts of `context.libCtxOk` (`context.libCtxOk_of_libCtxOkC`).
`trace.spanCtxOkC` is the chain form of `trace.spanCtxOk` (a span, `isSpan`, rather than otel's). -/
def context.libCtxOkC (ctx : GoInterfaceOk) : IProp GF :=
  iprop(metadata.incomingCtxOk ctx ∗
    metadata.outgoingCtxOkC ctx ∗
    _root_.Perennial.context.ctxValue ctx peer.peerKeyAny peer.peerRes ∗
    _root_.Perennial.context.ctxValue ctx trace.spanKeyVal trace.spanRes)

instance context.libCtxOkC_persistent (ctx : GoInterfaceOk) :
    Persistent (context.libCtxOkC (GF := GF) ctx) := by
  unfold context.libCtxOkC; infer_instance

/-- **`ctx`'s span is a span, as Perennial's chain says** (persistent; k8s 7f-4, T-a):
`trace.spanCtxOk` with `context.value`'s chain (`ctxValue`) at otel's `currentSpanKey` in place of
the WP form: the value returned satisfies `R`, and every value satisfying `R` is `nil` or a span. -/
def trace.spanCtxOkC (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ R : GoInterface → Prop,
    □ (∀ v : GoInterface, ⌜R v⌝ -∗ (⌜v = GoInterface.nil⌝ ∨ trace.isSpan v)) ∗
    _root_.Perennial.context.ctxValue ctx trace.spanKeyVal R)

instance trace.spanCtxOkC_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanCtxOkC (GF := GF) ctx) := by
  unfold trace.spanCtxOkC; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

theorem metadata.mdOutgoingKey_notIntPtr :
    _root_.Perennial.context.notIntPtrKey metadata.mdOutgoingKeyAny :=
  context.libKeys_notIntPtr _ (by simp)

theorem clientv3.chanKey_notIntPtr :
    _root_.Perennial.context.notIntPtrKey clientv3.chanKeyAny := by
  intro ki h
  simp only [GoInterface.ok.injEq] at h; subst h
  unfold go_etcd_io.etcd.client.v3.channelKeyContextKey.ty; simp

/-- A context's outgoing metadata selects no channel of clientv3's pool. -/
theorem metadata.outMD_noChanKey (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    metadata.outMD (GF := GF) ctx md ⊢ clientv3.noChanKey ctx := by
  iintro #H
  unfold metadata.outMD
  icases H with ⟨%v, -, -, #Hn⟩
  iexact Hn

/-- A context's outgoing metadata makes it grpc's. -/
theorem metadata.outgoingCtxOkC_of_outMD (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    metadata.outMD (GF := GF) ctx md ⊢ metadata.outgoingCtxOkC ctx := by
  iintro #H
  unfold metadata.outgoingCtxOkC
  iexists md
  iexact H

/-- `Background()` has no outgoing metadata. -/
theorem metadata.outMD_background :
    ⊢ metadata.outMD (GF := GF) _root_.Perennial.context.backgroundCtxVal none := by
  unfold metadata.outMD
  iexists GoInterface.nil
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_background
  isplitl []
  · iapply metadata.outgoingHeld_nil
  unfold clientv3.noChanKey
  iapply _root_.Perennial.context.ctxValue_background

/-- `TODO()` has no outgoing metadata. -/
theorem metadata.outMD_todo :
    ⊢ metadata.outMD (GF := GF) _root_.Perennial.context.todoCtxVal none := by
  unfold metadata.outMD
  iexists GoInterface.nil
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_todo
  isplitl []
  · iapply metadata.outgoingHeld_nil
  unfold clientv3.noChanKey
  iapply _root_.Perennial.context.ctxValue_todo

theorem metadata.outgoingCtxOkC_background :
    ⊢ metadata.outgoingCtxOkC (GF := GF) _root_.Perennial.context.backgroundCtxVal := by
  unfold metadata.outgoingCtxOkC
  iexists none
  iapply metadata.outMD_background

theorem metadata.outgoingCtxOkC_todo :
    ⊢ metadata.outgoingCtxOkC (GF := GF) _root_.Perennial.context.todoCtxVal := by
  unfold metadata.outgoingCtxOkC
  iexists none
  iapply metadata.outMD_todo

/-- **A child by `WithCancel` or a deadline constructor** has its parent's outgoing metadata. -/
theorem metadata.outMD_from (parent child : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗
      metadata.outMD parent md ⊢ metadata.outMD child md := by
  iintro ⟨#Hf, #Hp⟩
  unfold metadata.outMD
  icases Hp with ⟨%v, #Hv, #Hh, #Hn⟩
  iexists v
  iframe Hh
  unfold _root_.Perennial.context.ctxValueFrom
  isplitl []
  · iapply Hf
    · ipureintro; exact metadata.mdOutgoingKey_notIntPtr
    iexact Hv
  iunfold clientv3.noChanKey at Hn
  unfold clientv3.noChanKey
  iapply Hf
  · ipureintro; exact clientv3.chanKey_notIntPtr
  iexact Hn

/-- **A child by `WithCancel` or a deadline constructor** answers grpc's key as its parent. -/
theorem metadata.outgoingCtxOkC_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗
      metadata.outgoingCtxOkC parent ⊢ metadata.outgoingCtxOkC child := by
  iintro ⟨#Hf, #Hp⟩
  unfold metadata.outgoingCtxOkC
  icases Hp with ⟨%md, #Hp⟩
  iexists md
  iapply metadata.outMD_from
  iframe #

/-- Comparing a key with one of another dynamic type (or with `nil`) does not compare values. -/
theorem context.keyEqOk_of_ty_ne (k key : GoInterface)
    (hk : ∀ ki kk : GoInterfaceOk, k = GoInterface.ok ki → key = GoInterface.ok kk → ki.ty ≠ kk.ty) :
    ⊢ _root_.Perennial.context.keyEqOk (GF := GF) k key := by
  unfold _root_.Perennial.context.keyEqOk
  iintro !> %ki %kk %Φ %h
  obtain ⟨h1 | h1, h2⟩ := h
  · exact absurd h2 (hk ki kk h1.1 h1.2)
  · exact absurd h2.symm (hk kk ki h1.1 h1.2)

/-! #### The incoming metadata's chain laws (perheap step 0; all proved, none trusted) -/

theorem metadata.mdIncomingKey_notIntPtr :
    _root_.Perennial.context.notIntPtrKey metadata.mdIncomingKeyAny :=
  context.libKeys_notIntPtr _ (by simp)

/-- `Background()` has no incoming metadata. -/
theorem metadata.ctxInMD_background :
    ⊢ metadata.ctxInMD (GF := GF) _root_.Perennial.context.backgroundCtxVal none := by
  unfold metadata.ctxInMD
  iexists GoInterface.nil
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_background
  iapply metadata.incomingHeld_nil

/-- `TODO()` has no incoming metadata. -/
theorem metadata.ctxInMD_todo :
    ⊢ metadata.ctxInMD (GF := GF) _root_.Perennial.context.todoCtxVal none := by
  unfold metadata.ctxInMD
  iexists GoInterface.nil
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_todo
  iapply metadata.incomingHeld_nil

/-- **A child by `WithCancel` or a deadline constructor** (`ctxValueFrom`) has its parent's incoming
metadata. -/
theorem metadata.ctxInMD_from (parent child : GoInterfaceOk) md :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ metadata.ctxInMD parent md ⊢
      metadata.ctxInMD child md := by
  iintro ⟨#Hf, #H⟩
  unfold metadata.ctxInMD
  icases H with ⟨%v, #Hv, #Hh⟩
  iexists v
  iframe #
  unfold _root_.Perennial.context.ctxValueFrom
  iapply Hf
  · ipureintro; exact metadata.mdIncomingKey_notIntPtr
  iexact Hv

theorem metadata.incomingCtxOk_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ metadata.incomingCtxOk parent ⊢
      metadata.incomingCtxOk child := by
  iintro ⟨#Hf, #H⟩
  unfold metadata.incomingCtxOk
  icases H with ⟨%md, #H⟩
  iexists md
  iapply metadata.ctxInMD_from; iframe #

/-- **A `*cancelCtx` has its parent's incoming metadata** (was the axiom `incomingOf_cancelCtx`,
refuted: `notes/axiom-review/incomingof.md`; now a theorem of Perennial's chain). -/
theorem metadata.ctxInMD_cancel (c : Loc) (p : GoInterfaceOk) md :
    _root_.Perennial.context.ctxField c ↦□ (GoInterface.ok p) ∗ metadata.ctxInMD (GF := GF) p md ⊢
      metadata.ctxInMD
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.cancelCtx.ty) #c) md := by
  iintro ⟨#Hf, #H⟩
  iapply metadata.ctxInMD_from
  iframe #
  iapply _root_.Perennial.context.ctxValueFrom_cancel; iexact Hf

/-- **A `*timerCtx` has its parent's incoming metadata.** -/
theorem metadata.ctxInMD_timer (c : Loc) (p : GoInterfaceOk) md :
    _root_.Perennial.context.ctxField (_root_.Perennial.context.tcc c) ↦□ (GoInterface.ok p) ∗
      metadata.ctxInMD (GF := GF) p md ⊢
      metadata.ctxInMD
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.timerCtx.ty) #c) md := by
  iintro ⟨#Hf, #H⟩
  iapply metadata.ctxInMD_from
  iframe #
  iapply _root_.Perennial.context.ctxValueFrom_timer; iexact Hf

/-- **A `valueCtx` at a key of another type than grpc's** has its parent's incoming metadata. -/
theorem metadata.ctxInMD_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (hkey : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ google_golang_org.grpc.metadata.mdIncomingKey.ty) md :
    _root_.Perennial.context.vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      metadata.ctxInMD (GF := GF) p md ⊢
      metadata.ctxInMD
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) md := by
  iintro ⟨#Hf, #Hk, #Hv, #Hp⟩
  have hne : metadata.mdIncomingKeyAny ≠ key := by
    intro h
    exact hkey _ h.symm rfl
  unfold metadata.ctxInMD
  icases Hp with ⟨%v, #Hpv, #Hh⟩
  iexists v
  iframe #
  iapply _root_.Perennial.context.ctxValue_valueCtx q p key val
  iframe #
  isplitl []
  · iapply context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    simp only [GoInterface.ok.injEq] at h1
    subst h1
    exact (hkey kk h2).symm
  · simp only [hne, ↓reduceIte]
    iexact Hpv

/-- **The `valueAt` form** (`ctx.Value(mdIncomingKey{})` returns `v`), what a reader of the WP form
takes. -/
theorem metadata.ctxInMD_valueAt (ctx : GoInterfaceOk) md :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ metadata.ctxInMD ctx md ⊢
      ∃ v : GoInterface, context.valueAt ctx metadata.mdIncomingKeyAny (· = v) ∗
        metadata.incomingHeld v md := by
  iintro ⟨#Hpkg, #H⟩
  unfold metadata.ctxInMD
  icases H with ⟨%v, #Hv, #Hh⟩
  iexists v
  iframe #
  iapply context.valueAt_of_ctxValue; iframe #

/-- **A `valueCtx` at a key of another type than grpc's** has its parent's outgoing metadata. -/
theorem metadata.outMD_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (md : Option (GoString → Option (List GoString)))
    (hkey : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty)
    (hkeyc : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ go_etcd_io.etcd.client.v3.channelKeyContextKey.ty) :
    _root_.Perennial.context.vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      metadata.outMD (GF := GF) p md ⊢
      metadata.outMD
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) md := by
  iintro ⟨#Hf, #Hk, #Hv, #Hp⟩
  have hne : metadata.mdOutgoingKeyAny ≠ key := by
    intro h
    exact hkey _ h.symm rfl
  have hnec : clientv3.chanKeyAny ≠ key := by
    intro h
    exact hkeyc _ h.symm rfl
  unfold metadata.outMD
  icases Hp with ⟨%v, #Hpv, #Hh, #Hn⟩
  iexists v
  iframe Hh
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_valueCtx q p key val
    iframe #
    isplitl []
    · iapply context.keyEqOk_of_ty_ne
      intro ki kk h1 h2
      simp only [GoInterface.ok.injEq] at h1
      subst h1
      exact (hkey kk h2).symm
    · simp only [hne, ↓reduceIte]
      iexact Hpv
  iunfold clientv3.noChanKey at Hn
  unfold clientv3.noChanKey
  iapply _root_.Perennial.context.ctxValue_valueCtx q p key val
  iframe #
  isplitl []
  · iapply context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    simp only [GoInterface.ok.injEq] at h1
    subst h1
    exact (hkeyc kk h2).symm
  · simp only [hnec, ↓reduceIte]
    iexact Hn

/-- **A `valueCtx` at a key of another type than grpc's** answers grpc's key as its parent. -/
theorem metadata.outgoingCtxOkC_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (hkey : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty)
    (hkeyc : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ go_etcd_io.etcd.client.v3.channelKeyContextKey.ty) :
    _root_.Perennial.context.vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      metadata.outgoingCtxOkC (GF := GF) p ⊢
      metadata.outgoingCtxOkC
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) := by
  iintro ⟨#Hf, #Hk, #Hv, #Hp⟩
  unfold metadata.outgoingCtxOkC
  icases Hp with ⟨%md, #Hp⟩
  iexists md
  iapply metadata.outMD_valueCtx q p key val md hkey hkeyc
  iframe #

/-- **A `valueCtx` at grpc's own key** (`metadata.NewOutgoingContext`, `AppendToOutgoingContext`)
holding a `rawMD` grpc made with the view `f` has the outgoing metadata `f`, whatever its parent. -/
theorem metadata.outMD_ownKey [md_sem : google_golang_org.grpc.metadata.Assumptions]
    (q : Loc) (p : GoInterfaceOk) (val : GoInterface) (f : GoString → Option (List GoString)) :
    _root_.Perennial.context.vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      □ metadata.builtRawMDRaw (GF := GF) val f ∗ clientv3.noChanKey p ⊢
      metadata.outMD (GF := GF)
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) (some f) := by
  iintro ⟨#Hf, #Hk, #Hv, #Hb, #Hn⟩
  unfold metadata.outMD
  iexists val
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_valueCtx q p metadata.mdOutgoingKeyAny val
    iframe #
    isplitl []
    · unfold _root_.Perennial.context.keyEqOk
      iintro !> %ki %kk %Φ %h HΦ
      obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
        simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
        simp only [decide_true] <;> wp_auto <;> iexact HΦ
    · simp only [↓reduceIte]
      ipureintro; trivial
  isplitl []
  · unfold metadata.outgoingHeld
    iright
    iexists f
    iframe Hb
    ipureintro; rfl
  iunfold clientv3.noChanKey at Hn
  unfold clientv3.noChanKey
  iapply _root_.Perennial.context.ctxValue_valueCtx q p metadata.mdOutgoingKeyAny val
  iframe #
  isplitl []
  · iapply context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    simp only [GoInterface.ok.injEq] at h1 h2
    subst h1 h2
    unfold go_etcd_io.etcd.client.v3.channelKeyContextKey.ty
      google_golang_org.grpc.metadata.mdOutgoingKey.ty
    simp
  · have hne : clientv3.chanKeyAny ≠ metadata.mdOutgoingKeyAny := by
      intro h
      simp only [interface.mkOk, GoInterface.ok.injEq, GoInterfaceOk.mk.injEq] at h
      have h1 := h.1
      unfold go_etcd_io.etcd.client.v3.channelKeyContextKey.ty
        google_golang_org.grpc.metadata.mdOutgoingKey.ty at h1
      simp at h1
    simp only [hne, ↓reduceIte]
    iexact Hn

/-- **A context of a type `value()` does not special-case** (k8s's `channelContext`, etcd's
`valCtx`): its own `Value` is what the chain calls, so the WP form gives the chain form. -/
theorem metadata.outMD_raw (ctx : GoInterfaceOk) (v : GoInterface)
    (md : Option (GoString → Option (List GoString)))
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    context.valueAt (GF := GF) ctx metadata.mdOutgoingKeyAny (· = v) ∗ metadata.outgoingHeld v md ∗
      context.valueAt ctx clientv3.chanKeyAny (· = GoInterface.nil) ⊢
      metadata.outMD ctx md := by
  iintro ⟨#Hv, #Hh, #Hc⟩
  unfold metadata.outMD
  iexists v
  iframe Hh
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_other ctx _ _ hty
    unfold context.valueAt
    iexact Hv
  unfold clientv3.noChanKey
  iapply _root_.Perennial.context.ctxValue_other ctx _ _ hty
  iunfold context.valueAt at Hc
  iexact Hc

/-- **A context of a type `value()` does not special-case**: the WP form gives the chain form. -/
theorem metadata.outgoingCtxOkC_raw (ctx : GoInterfaceOk)
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    metadata.outgoingCtxOk (GF := GF) ctx ∗
      context.valueAt ctx clientv3.chanKeyAny (· = GoInterface.nil) ⊢ metadata.outgoingCtxOkC ctx := by
  iintro ⟨#H, #Hc⟩
  unfold metadata.outgoingCtxOk metadata.outgoingCtxOkC
  icases H with ⟨%v, %md, #Hv, #Hh⟩
  iexists md
  iapply metadata.outMD_raw ctx v md hty
  iframe #

/-- **Back to the WP form**, what the readers take (`FromOutgoingContext`, `kaCtxOk`,
`AppendToOutgoingContext`'s premise; D3). -/
theorem metadata.outgoingCtxOk_of_outMD (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ metadata.outMD ctx md ⊢
      metadata.outgoingCtxOk ctx := by
  iintro ⟨#Hpkg, #H⟩
  unfold metadata.outMD metadata.outgoingCtxOk
  icases H with ⟨%v, #Hv, #Hh, -⟩
  iexists v, md
  iframe Hh
  iapply context.valueAt_of_ctxValue
  iframe #

/-- **Back to the WP form** from `outgoingCtxOkC`. -/
theorem metadata.outgoingCtxOk_of_C (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ metadata.outgoingCtxOkC ctx ⊢
      metadata.outgoingCtxOk ctx := by
  iintro ⟨#Hpkg, #H⟩
  unfold metadata.outgoingCtxOkC
  icases H with ⟨%md, #H⟩
  iapply metadata.outgoingCtxOk_of_outMD ctx md
  iframe #

/-- A child of `TODO()` (`WithCancel`, the deadline constructors) has grpc's outgoing metadata (none),
in the chain form. -/
theorem metadata.outgoingCtxOkC_todoFrom (ctx : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.todoCtxVal ctx ⊢
      metadata.outgoingCtxOkC ctx := by
  iintro #Hf
  iapply metadata.outgoingCtxOkC_from
  iframe #
  iapply metadata.outgoingCtxOkC_todo

/-- A child of `Background()`, in the chain form. -/
theorem metadata.outgoingCtxOkC_bgFrom (ctx : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.backgroundCtxVal ctx ⊢
      metadata.outgoingCtxOkC ctx := by
  iintro #Hf
  iapply metadata.outgoingCtxOkC_from
  iframe #
  iapply metadata.outgoingCtxOkC_background

/-- A child of `Background()` has no outgoing metadata. -/
theorem metadata.outMD_bgFrom (ctx : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.backgroundCtxVal ctx ⊢
      metadata.outMD ctx none := by
  iintro #Hf
  iapply metadata.outMD_from
  iframe #
  iapply metadata.outMD_background

/-- A child of `TODO()` has no outgoing metadata. -/
theorem metadata.outMD_todoFrom (ctx : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.todoCtxVal ctx ⊢
      metadata.outMD ctx none := by
  iintro #Hf
  iapply metadata.outMD_from
  iframe #
  iapply metadata.outMD_todo

/-- **`WithValue` at a key of another type than grpc's keeps the WP form** (premise fixes 8:
`lessor.KeepAlive`'s `WithValue(ctx, keepAliveCtxKey{}, &ctx)`, `kaCtxOk`). -/
theorem metadata.outgoingCtxOk_of_valueWand (parent c' key : GoInterfaceOk) (v : GoInterface)
    (hk : google_golang_org.grpc.metadata.mdOutgoingKey.ty ≠ key.ty) :
    (□ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          ⌜k = GoInterface.ok key → R v⌝ -∗
          (⌜k ≠ GoInterface.ok key⌝ -∗
            {{ True }} (App (Val #(methods parent.ty go!"Value" parent.v)) (Val #k))
            {{ (w : GoInterface), RET #w; ⌜R w⌝ }}) -∗
          {{ True }} (App (Val #(methods c'.ty go!"Value" c'.v)) (Val #k))
          {{ (w : GoInterface), RET #w; ⌜R w⌝ }})) -∗
      metadata.outgoingCtxOk (GF := GF) parent -∗ metadata.outgoingCtxOk c' := by
  iintro #Hw #Hp
  unfold metadata.outgoingCtxOk
  icases Hp with ⟨%vo, %omd, #Ho, #Hho⟩
  iexists vo, omd; iframe Hho
  iapply context.valueAt_of_valueWand parent c' key v _ _
    (by intro k' h; simp only [metadata.mdOutgoingKeyAny, interface.mkOk,
      GoInterface.ok.injEq] at h; subst h; exact hk) $$ Hw Ho

/-- **The chain form gives the WP form** (k8s 7f-4, Revision 1, m3): `context.libCtxOkC` gives
`context.libCtxOk` (`ctxValue_Value` at each key), so `srvRawStreamIs`'s `grpcRunCtx` claims no more
of the run context's library values than its chain form. -/
theorem context.libCtxOk_of_libCtxOkC (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ context.libCtxOkC ctx ⊢ context.libCtxOk ctx := by
  iintro ⟨#Hpkg, #H⟩
  unfold context.libCtxOkC metadata.outgoingCtxOkC
  icases H with ⟨#Hi, ⟨%omd, #Ho⟩, #Hp, #Hs⟩
  unfold context.libCtxOk peer.peerCtxOk
    trace.spanValOk
  isplitl []
  · iexact Hi
  isplitl []
  · iapply metadata.outgoingCtxOk_of_outMD ctx omd; iframe #
  isplitl []
  · iapply context.valueAt_of_ctxValue; iframe #
  · iapply context.valueAt_of_ctxValue; iframe #

/-- **The chain form of the span fact gives its WP form** (m3): `trace.spanCtxOkC` gives
`trace.spanCtxOk`. -/
theorem trace.spanCtxOk_of_spanCtxOkC (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ trace.spanCtxOkC ctx ⊢ trace.spanCtxOk ctx := by
  iintro ⟨#Hpkg, #H⟩
  unfold trace.spanCtxOkC
  icases H with ⟨%R, #HR, #Hv⟩
  unfold trace.spanCtxOk
  iexists R
  iframe #
  imodintro
  iintro %Φ !> - HΦ
  iapply _root_.Perennial.context.ctxValue_Value ctx trace.spanKeyVal R $$ [] [HΦ]
  · iframe #
  iexact HΦ

/-- **`WithCancel` and the deadline constructors carry the chain form** (`ctxValueFrom`). -/
theorem context.libCtxOkC_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ context.libCtxOkC parent ⊢
      context.libCtxOkC child := by
  iintro ⟨#Hf, #H⟩
  unfold context.libCtxOkC
  icases H with ⟨#Hi, #Ho, #Hp, #Hs⟩
  ihave #Hf' := Hf
  iunfold _root_.Perennial.context.ctxValueFrom at Hf'
  isplitl []
  · iapply metadata.incomingCtxOk_from; iframe #
  isplitl []
  · iapply metadata.outgoingCtxOkC_from; iframe #
  isplitl []
  · iapply Hf'
    · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iexact Hp
  · iapply Hf'
    · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iexact Hs

/-- **`WithCancel` and the deadline constructors carry the span fact's chain form.** -/
theorem trace.spanCtxOkC_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ trace.spanCtxOkC parent ⊢
      trace.spanCtxOkC child := by
  iintro ⟨#Hf, #H⟩
  unfold trace.spanCtxOkC
  icases H with ⟨%R, #HR, #Hv⟩
  iexists R
  iframe #
  unfold _root_.Perennial.context.ctxValueFrom
  iapply Hf
  · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
  iexact Hv

end laws

end EtcdGrove
end Perennial
