/-
`context.WithValue` at etcd's five keys: the context facts of `Spec/context/WithValue.lean`, proved from
Perennial's `WithValue`, whose post gives the new `*valueCtx`'s fields (until 2026-12-28 the axiom
`context.WithValue.wp_core`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.context.WithValue
public import Proof.context.LibKeysChain
public import Perennial.Proof.context.ValueCtxContext
public import Perennial.Proof.context.Link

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
variable [package_sem : context.Assumptions]

/-- The five keys `context.WithValue.spec` admits. -/
abbrev context.WithValue.keyOk (key : GoInterfaceOk) : Prop :=
    key = ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
        #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex)⟩ ∨
      key = ⟨go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
        #(zero_val go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix)⟩ ∨
      key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey)⟩ ∨
      key = ⟨go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
        #(zero_val go_etcd_io.etcd.pkg.v3.traceutil.TraceKey)⟩ ∨
      key = ⟨go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty,
        #(zero_val go_etcd_io.etcd.client.v3.keepAliveCtxKey)⟩

/-- Comparing a key of an empty struct type with itself does not panic. -/
theorem context.WithValue.keyEqOk_self (key : GoInterfaceOk) (hk : context.WithValue.keyOk key) :
    ⊢ context.keyEqOk (GF := GF) (GoInterface.ok key) (GoInterface.ok key) := by
  unfold context.keyEqOk
  iintro !> %ki %kk %Φ %h HΦ
  obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
    simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp only [decide_true] <;> wp_auto <;> iexact HΦ

/-- The five keys are of a comparable type. -/
theorem context.WithValue.keyComparable (key : GoInterfaceOk) (hk : context.WithValue.keyOk key) :
    reflect.comparableN 2 key.ty = some true := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- None of the five keys is a `*int`. -/
theorem context.WithValue.key_notIntPtr (key : GoInterfaceOk) (hk : context.WithValue.keyOk key) :
    context.notIntPtrKey (GoInterface.ok key) := by
  intro ki h
  cases h
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
      go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
      go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
      go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty]

/-- None of the five keys is grpc's incoming-metadata key. -/
theorem context.WithValue.key_ne_mdIncoming (key : GoInterfaceOk) (hk : context.WithValue.keyOk key) :
    ∀ k' : GoInterfaceOk, metadata.mdIncomingKeyAny = GoInterface.ok k' → k'.ty ≠ key.ty := by
  intro k' h
  simp only [metadata.mdIncomingKeyAny, interface.mkOk, GoInterface.ok.injEq] at h
  subst h
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
      go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
      go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
      go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty,
      go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty]

/-- **What a `*valueCtx`'s fields say it answers.** -/
theorem context.valueFromParent_valueCtx (q : Loc) (parent key : GoInterfaceOk) (v : GoInterface) :
    context.vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      context.keyEqOk (GoInterface.ok key) (GoInterface.ok key) ⊢
      context.valueFromParent (GF := GF) parent
        (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q) key v := by
  iintro ⟨#Hf, #Hk, #Hv, #Hself⟩
  unfold context.valueFromParent
  iintro !> %k %R %h1 %h2 Hp
  iapply context.ctxValue_valueCtx q parent (GoInterface.ok key) v
  iframe Hf Hk Hv
  by_cases h : k = GoInterface.ok key
  · subst h
    iframe Hself
    simp only [↓reduceIte]
    ipureintro; exact h2 rfl
  · isplitl []
    · iapply context.keyEqOk_of_ty_ne
      intro ki kk e1 e2
      cases e2
      exact h1.resolve_left h ki e1
    · simp only [h, ↓reduceIte]
      iapply Hp
      ipureintro; exact h

theorem mvcc.txnCtx_valueCtx (q : Loc) (parent key : GoInterfaceOk) (v : GoInterface)
    (hk : context.notIntPtrKey (GoInterface.ok key)) (cd : context.ContextDesc (IProp GF))
    (vs : GMap GoInterface GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      context.vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗ mvcc.txnCtx parent cd ⊢
      mvcc.txnCtx (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q)
        { cd with Values := vs } := by
  iintro ⟨#Hpkg, #Hf, #Hk, #Hv, #Hp⟩
  unfold mvcc.txnCtx
  icases Hp with (#Hp | #Hp)
  · ileft
    unfold mvcc.doneNil
    iintro !> %Φ !> - HΦ
    iapply context.wp_valueCtx_Done q parent $$ Hf
    iapply Hp
    · itrivial
    iexact HΦ
  · iright
    iapply context.isContext_valueCtx_notIntPtr q parent (GoInterface.ok key) v
      { cd with Values := vs } hk
    iframe #

theorem context.WithValue.wp_proof [HasExt reflectExt] :
    context.WithValue.spec (GF := GF) (hG := hG) := by
  intro parent key v
  iintro %Φ ⟨#Hpkg, %hk⟩ HΦ
  wp_apply context.wp_WithValue parent key v 2 (context.WithValue.keyComparable key hk) $$ [$Hpkg]
    as %q ⟨#Hf, #Hk, #Hv⟩
  have hni := context.WithValue.key_notIntPtr key hk
  ihave #Htx : □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗
      mvcc.txnCtx (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q)
        { cd with Values := ∅ }) $$ []
  · iintro !> %cd #Hp
    iapply mvcc.txnCtx_valueCtx q parent key v hni cd ∅
    iframe #
  ihave #Hic : □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
      context.isContext (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q)
        { cd with Values := ∅ }) $$ []
  · iintro !> %cd #Hp
    iapply context.isContext_valueCtx_notIntPtr q parent (GoInterface.ok key) v
      { cd with Values := ∅ } hni
    iframe #
  ihave #Hval : context.valueFromParent parent
      (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q) key v $$ []
  · iapply context.valueFromParent_valueCtx q parent key v
    iframe #
    iapply context.WithValue.keyEqOk_self key hk
  iapply HΦ $$ %(interface.ok (interface.mk (go.GoType.PointerType context.valueCtx.ty) #q))
  isplitl []
  · ipureintro; intro h; cases h
  isplitl []
  · iintro !> %cd #Hp
    iexists _, ∅
    isplitl []; · ipureintro; rfl
    isplitl []; · ipureintro; rfl
    iapply Htx $$ Hp
  isplitl []
  · iintro !> %cd #Hp
    iexists _, ∅
    isplitl []; · ipureintro; rfl
    isplitl []; · ipureintro; rfl
    iapply Hic $$ Hp
  iexists _, ∅
  isplitl []; · ipureintro; rfl
  isplitl []; · ipureintro; rfl
  isplitl []
  · iintro !> %md #Hmd
    unfold metadata.ctxInMD
    icases Hmd with ⟨%w, #Hw, #Hh⟩
    iexists w
    iframe Hh
    iapply context.valueFromParent_ne parent _ key v _ _ (context.WithValue.key_ne_mdIncoming key hk)
    iframe #
  isplitl []; · iexact Htx
  isplitl []; · iexact Hic
  isplitl []
  · iintro !> %t %h
    obtain ⟨h1, h2, h3⟩ := h
    have hkey : GoInterface.ok key = traceutil.traceKeyVal := by
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact absurd h1 (by simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty,
          go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty])
      · exact absurd h1 (by simp [go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty,
          go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty])
      · exact absurd h1 (by simp [go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty,
          go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty])
      · rfl
      · exact absurd h1 (by simp [go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty,
          go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty])
    unfold traceutil.ctxTraceIs
    rw [← hkey]
    iapply context.valueFromParent_key parent _ key v (traceutil.traceValIs · (some t)) ⟨h2, h3⟩ $$ Hval
  isplitl []
  · iintro !> %o %h #Ho
    unfold traceutil.ctxTraceIs
    iapply context.valueFromParent_ne parent _ key v _ _ (by
      intro k' e
      simp only [traceutil.traceKeyVal, interface.mkOk, GoInterface.ok.injEq] at e
      subst e
      exact fun e => h e.symm)
    iframe #
  isplitl []; · iexact Hval
  iexists q
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
