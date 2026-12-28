/-
**`context.WithValue` over the real code, its `Value` in Perennial's chain form** (2026-12-28). What the
axiom `context.WithValue.wp_core` (`WithValue.lean`) claims, proved from Perennial's `WithValue` for etcd's
five keys, with one difference: the parent's answer at another key is taken and given as
`context.ctxValue` (Perennial's chain), not as a Hoare triple of `parent.Value`. `valueCtx.Value(k)` at
another key calls `value(c.Context, k)` (go1.27.3 `src/context/context.go:761-765, 776-800`), which reads
the fields of the parents of `context`'s own types and calls no `Value` method of theirs, so a triple of
`parent.Value` says nothing of it in the logic; the chain does. Lean-first (no Rocq counterpart).
-/
module

public import Proof.context.LibKeysChain
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.TxnRange
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.pkg.v3.traceutil.Defs
public import Code.go_etcd_io.etcd.client.v3
public import Perennial.Spec.context.WithValue
public import Perennial.Proof.context.ValueCtxContext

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
variable [package_sem : _root_.Perennial.context.Assumptions]

/-- **What a `*valueCtx` over `parent` answers and is** (from its fields): at another key of another type
what `parent`'s chain does; a `txnCtx` or an `isContext` if `parent` is, at the same descriptor. -/
theorem context.valueCtx_chain (q : Loc) (parent key : GoInterfaceOk) (v k : GoInterface)
    (R : GoInterface → Prop) (hk : ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v ∗
      _root_.Perennial.context.ctxValue (GF := GF) parent k R ⊢
      _root_.Perennial.context.ctxValue
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) k R := by
  iintro ⟨#Hf, #Hk, #Hv, #Hp⟩
  have hne : k ≠ GoInterface.ok key := fun h => hk key h rfl
  iapply _root_.Perennial.context.ctxValue_valueCtx q parent (GoInterface.ok key) v
  iframe #
  isplitl []
  · iapply _root_.Perennial.context.keyEqOk_of_ty_ne
    intro ki kk h1 h2
    cases h2
    exact hk ki h1
  · simp only [hne, ↓reduceIte]
    iexact Hp

theorem mvcc.txnCtx_valueCtx
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (q : Loc) (parent key : GoInterfaceOk) (v : GoInterface)
    (hk : _root_.Perennial.context.notIntPtrKey (GoInterface.ok key))
    (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v ∗ mvcc.txnCtx parent cd ⊢
      mvcc.txnCtx
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q) cd := by
  iintro ⟨#Hpkg, #Hf, #Hk, #Hv, #Hp⟩
  unfold mvcc.txnCtx
  icases Hp with (#Hp | #Hp)
  · ileft
    unfold mvcc.doneNil
    iintro !> %Φ !> - HΦ
    iapply _root_.Perennial.context.wp_valueCtx_Done q parent $$ Hf
    iapply Hp
    · itrivial
    iexact HΦ
  · iright
    iapply _root_.Perennial.context.isContext_valueCtx_notIntPtr_of wp_VLoad q parent
      (GoInterface.ok key) v cd hk
    iframe #

/-- **`traceutil.TraceKey{}`'s own value** in the chain form. -/
theorem traceutil.traceKey_chain [go_etcd_io.etcd.pkg.v3.traceutil.Assumptions]
    (q : Loc) (parent : GoInterfaceOk) (v : GoInterface) :
    _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok parent) ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ traceutil.traceKeyVal ∗
      structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v ⊢
      _root_.Perennial.context.ctxValue (GF := GF)
        (interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q)
        traceutil.traceKeyVal (· = v) := by
  iintro ⟨#Hf, #Hk, #Hv⟩
  iapply _root_.Perennial.context.ctxValue_valueCtx q parent traceutil.traceKeyVal v
  iframe #
  isplitl []
  · unfold _root_.Perennial.context.keyEqOk
    iintro !> %ki %kk %Φ %h HΦ
    obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
      simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
      simp only [decide_true] <;> wp_auto <;> iexact HΦ
  · simp only [↓reduceIte]
    ipureintro; trivial

/-- **`context.WithValue(parent, key, v)`, over the real code** (for a comparable key that is no `*int`):
the new `*valueCtx`, its fields, and its context facts. -/
theorem context.WithValue.wp_chain
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (parent key : GoInterfaceOk) (v : GoInterface) (n : Nat)
    (hc : reflect.comparableN n key.ty = some true)
    (hk : _root_.Perennial.context.notIntPtrKey (GoInterface.ok key)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
        (Val #(GoInterface.ok key))) (Val #v))
    {{ (c' : GoInterfaceOk), RET #(GoInterface.ok c');
        □ (∀ cd : context.ContextDesc (IProp GF), mvcc.txnCtx parent cd -∗ mvcc.txnCtx c' cd) ∗
        □ (∀ cd : context.ContextDesc (IProp GF), context.isContext parent cd -∗
          context.isContext c' cd) ∗
        □ (∀ (k : GoInterface) (R : GoInterface → Prop),
          ⌜∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
          _root_.Perennial.context.ctxValue parent k R -∗
          _root_.Perennial.context.ctxValue c' k R) ∗
        (∃ q : Loc, ⌜c' = interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q⌝ ∗
          _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok parent) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
          structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v) }} := by
  iintro %Φ #Hpkg HΦ
  wp_apply wp_WithValue parent key v n hc $$ [$Hpkg] as %q ⟨#Hf, #Hk, #Hv⟩
  iapply HΦ $$ %(interface.mk (go.GoType.PointerType _root_.Perennial.context.valueCtx.ty) #q)
  isplitl []
  · iintro !> %cd #Hp
    iapply mvcc.txnCtx_valueCtx wp_VLoad q parent key v hk cd
    iframe #
  isplitl []
  · iintro !> %cd #Hp
    iapply _root_.Perennial.context.isContext_valueCtx_notIntPtr_of wp_VLoad q parent
      (GoInterface.ok key) v cd hk
    iframe #
  isplitl []
  · iintro !> %k %R %h #Hp
    iapply context.valueCtx_chain q parent key v k R h
    iframe #
  iexists q
  iframe #
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
