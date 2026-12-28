/-
**grpc's outgoing metadata, in the chain form** (premise-fixes-8, part C1, 2026-11-11; the Scope's
C.1, decision D3). Lean-first.

The facts about a context's library keys are in Perennial's chain form (`ctxValue`,
`Perennial/Proof/context/CtxValue.lean`): a WP fact about `ctx.Value` does not cross `context.WithCancel`
or `context.WithValue`, because Go's `value()` walks the parent chain of the context package's own types
without calling the parent's `Value`. The chain form does cross them.

* `metadata.outMD ctx md` (persistent; errdesc stage 1, 2026-11-20): `ctx`'s outgoing metadata is `md`;
  `metadata.outgoingCtxOkC ctx`: some `md` (both in `LibKeys.lean`).
* `context.libCtxOk` and `trace.spanCtxOk` are in that form too since 2026-12-28 (until then WP facts, with
  chain-form twins).

Laws (all proved): `Background()`, `TODO()` (`_background`, `_todo`); a child by `WithCancel` or the
deadline constructors (`_from`); a `valueCtx` at another key (`_valueCtx`) or at grpc's own key holding a
`rawMD` grpc made (`_ownKey`). A reader that calls `ctx.Value` itself uses `context.valueAt_of_ctxValue`.
-/
module

public import Proof.context.LibKeys

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.context.Assumptions]

theorem metadata.mdOutgoingKey_notIntPtr :
    _root_.Perennial.context.notIntPtrKey metadata.mdOutgoingKeyAny :=
  context.libKeys_notIntPtr _ (by simp)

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
  iapply metadata.outgoingHeld_nil

/-- `TODO()` has no outgoing metadata. -/
theorem metadata.outMD_todo :
    ⊢ metadata.outMD (GF := GF) _root_.Perennial.context.todoCtxVal none := by
  unfold metadata.outMD
  iexists GoInterface.nil
  isplitl []
  · iapply _root_.Perennial.context.ctxValue_todo
  iapply metadata.outgoingHeld_nil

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
  icases Hp with ⟨%v, #Hv, #Hh⟩
  iexists v
  iframe Hh
  unfold _root_.Perennial.context.ctxValueFrom
  iapply Hf
  · ipureintro; exact metadata.mdOutgoingKey_notIntPtr
  iexact Hv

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
  · iapply _root_.Perennial.context.keyEqOk_of_ty_ne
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
      kk.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty) :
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
  unfold metadata.outMD
  icases Hp with ⟨%v, #Hpv, #Hh⟩
  iexists v
  iframe Hh
  iapply _root_.Perennial.context.ctxValue_valueCtx q p key val
  iframe #
  isplitl []
  · iapply _root_.Perennial.context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    simp only [GoInterface.ok.injEq] at h1
    subst h1
    exact (hkey kk h2).symm
  · simp only [hne, ↓reduceIte]
    iexact Hpv

/-- **A `valueCtx` at a key of another type than grpc's** answers grpc's key as its parent. -/
theorem metadata.outgoingCtxOkC_valueCtx (q : Loc) (p : GoInterfaceOk) (key val : GoInterface)
    (hkey : ∀ kk : GoInterfaceOk, key = GoInterface.ok kk →
      kk.ty ≠ google_golang_org.grpc.metadata.mdOutgoingKey.ty) :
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
  iapply metadata.outMD_valueCtx q p key val md hkey
  iframe #

/-- **A `valueCtx` at grpc's own key** (`metadata.NewOutgoingContext`, `AppendToOutgoingContext`)
holding a `rawMD` grpc made with the view `f` has the outgoing metadata `f`, whatever its parent. -/
theorem metadata.outMD_ownKey [md_sem : google_golang_org.grpc.metadata.Assumptions]
    (q : Loc) (p : GoInterfaceOk) (val : GoInterface) (f : GoString → Option (List GoString)) :
    _root_.Perennial.context.vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdOutgoingKeyAny ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ val ∗
      □ metadata.builtRawMDRaw (GF := GF) val f ⊢
      metadata.outMD (GF := GF)
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) (some f) := by
  iintro ⟨#Hf, #Hk, #Hv, #Hb⟩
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
  · unfold metadata.outgoingHeld
    iright
    iexists f
    iframe Hb
    ipureintro; rfl

/-- **A context of a type `value()` does not special-case** (k8s's `channelContext`, etcd's
`valCtx`): its own `Value` is what the chain calls, so the WP form gives the chain form. -/
theorem metadata.outMD_raw (ctx : GoInterfaceOk) (v : GoInterface)
    (md : Option (GoString → Option (List GoString)))
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    context.valueAt (GF := GF) ctx metadata.mdOutgoingKeyAny (· = v) ∗ metadata.outgoingHeld v md ⊢
      metadata.outMD ctx md := by
  iintro ⟨#Hv, #Hh⟩
  unfold metadata.outMD
  iexists v
  iframe Hh
  iapply _root_.Perennial.context.ctxValue_other ctx _ _ hty
  unfold context.valueAt
  iexact Hv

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

/-- **`WithValue` at a key of another type than grpc's keeps the outgoing metadata** (`lessor.KeepAlive`'s
`WithValue(ctx, keepAliveCtxKey{}, &ctx)`, `kaCtxOk`). -/
theorem metadata.outgoingCtxOkC_of_valueFromParent (parent c' key : GoInterfaceOk) (v : GoInterface)
    (hk : google_golang_org.grpc.metadata.mdOutgoingKey.ty ≠ key.ty) :
    context.valueFromParent (GF := GF) parent c' key v ∗ metadata.outgoingCtxOkC parent ⊢
      metadata.outgoingCtxOkC c' := by
  iintro ⟨#Hw, #Hp⟩
  unfold metadata.outgoingCtxOkC metadata.outMD
  icases Hp with ⟨%omd, %vo, #Ho, #Hho⟩
  iexists omd, vo; iframe Hho
  iapply context.valueFromParent_ne parent c' key v _ _
    (by intro k' h; simp only [metadata.mdOutgoingKeyAny, interface.mkOk,
      GoInterface.ok.injEq] at h; subst h; exact hk)
  iframe #

/-- **`WithCancel` and the deadline constructors carry the chain form** (`ctxValueFrom`). -/
theorem context.libCtxOk_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ context.libCtxOk parent ⊢
      context.libCtxOk child := by
  iintro ⟨#Hf, #H⟩
  unfold context.libCtxOk
  unfold peer.peerCtxOk trace.spanValOk
  icases H with ⟨#Hi, #Ho, ⟨%vp, #Hp, #Hhp⟩, #Hs⟩
  ihave #Hf' := Hf
  iunfold _root_.Perennial.context.ctxValueFrom at Hf'
  isplitl []
  · iapply metadata.incomingCtxOk_from; iframe #
  isplitl []
  · iapply metadata.outgoingCtxOkC_from; iframe #
  isplitl []
  · iexists vp; iframe Hhp
    iapply Hf'
    · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iexact Hp
  · iapply Hf'
    · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iexact Hs

/-- **`WithCancel` and the deadline constructors carry the span fact's chain form.** -/
theorem trace.spanCtxOk_from (parent child : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) parent child ∗ trace.spanCtxOk parent ⊢
      trace.spanCtxOk child := by
  iintro ⟨#Hf, #H⟩
  unfold trace.spanCtxOk
  icases H with ⟨%R, #HR, #Hv⟩
  iexists R
  iframe #
  unfold _root_.Perennial.context.ctxValueFrom
  iapply Hf
  · ipureintro; exact context.libKeys_notIntPtr _ (by simp)
  iexact Hv

end laws

/-! `ctxValueFrom`'s transitivity and a `Background()` child's span (from `EtcdServer__publishV3.lean`,
2026-12-07: `claimLeasePrimary`'s proof uses them too). -/

section bgFrom
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

open Iris.ProofMode in
/-- `ctxValueFrom` is transitive. -/
theorem ctxValueFrom_trans' {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [_root_.Perennial.context.Assumptions]
    (a b c : GoInterfaceOk) :
    _root_.Perennial.context.ctxValueFrom (GF := GF) a b ∗ _root_.Perennial.context.ctxValueFrom b c ⊢
      _root_.Perennial.context.ctxValueFrom a c := by
  iintro ⟨#H1, #H2⟩
  unfold _root_.Perennial.context.ctxValueFrom
  iintro !> %k %R %hk #Hv
  iapply H2
  · ipureintro; exact hk
  iapply H1
  · ipureintro; exact hk
  iexact Hv

open Iris.ProofMode in
/-- A child of `Background()` (`ctxValueFrom`) carries no span (`trace.spanCtxOk`). -/
theorem spanCtxOk_bgFrom' {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
    [_root_.Perennial.context.Assumptions]
    (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom (GF := GF) _root_.Perennial.context.backgroundCtxVal ctx ⊢
      trace.spanCtxOk ctx := by
  iintro ⟨#Hpkg, #Hf⟩
  iapply trace.spanCtxOk_from _root_.Perennial.context.backgroundCtxVal ctx
  iframe Hf
  unfold trace.spanCtxOk
  iexists (· = interface.nil)
  isplitl []
  · iintro !> %v %hv; ileft; ipureintro; exact hv
  iapply _root_.Perennial.context.ctxValue_background

end bgFrom

end EtcdGrove
end Perennial
