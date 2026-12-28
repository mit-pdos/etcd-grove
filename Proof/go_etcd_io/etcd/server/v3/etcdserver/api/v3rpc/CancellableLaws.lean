/-
**etcd's `*cancellableContext` is a weak handler context** (k8s 7f-4, step 4). Lean-first.

`v3rpc.srvCtxWeak_cc`: from the handle (`v3rpc.ccHandle l c1 cd`) and `Err`'s triple
(`v3rpc.cancellableContext.Err.spec`), the wrapper `l` is a weak context described by `cd`
(`srvCtxWeak (ccCtx l) cd`): `Deadline`, `Done` and `Value` are promoted to the embedded
`WithCancel` child `c1` (`rw [method_unfold]`, the field load, `c1`'s `isContext` clause); `Err` is
the wrapper's own (its triple, at `b = false` and `b = true`); the Done channel's freshness and
`closedchan` are `c1`'s; the wrapper's innermost `*cancelCtx` is `c1`'s (`v3rpc.innerCancelCtxX_cc`), so
`parentCancelCtx(l)` finds it (Perennial's `context.wp_parentCancelCtx_innerX_of`). And
`v3rpc.ctxCauseOk_cc`: its errors are context errors or etcd's no-leader error, its causes context errors
(until 2026-12-28 the axiom `v3rpc.ctxCauseOk_cancellable`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext__Err

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The wrapper `l`'s innermost `*cancelCtx` is that of the context `c1` it embeds**, found through its
promoted `Value`. -/
theorem v3rpc.innerCancelCtxX_cc (l : Loc) (c1 : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.ccHandle l c1 cd ⊢
      _root_.Perennial.context.innerCancelCtxX v3rpc.ctxErrs (v3rpc.ccCtx l) cd := by
  iintro ⟨#Hpkg, #Hh⟩
  iunfold v3rpc.ccHandle at Hh
  icases Hh with ⟨%c, %γ, %cancel, %e, %γp, -, -, #Hf, -, -, #HcX, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold _root_.Perennial.context.isContextX at HcX
  icases HcX with ⟨-, #HPar⟩
  iunfold _root_.Perennial.context.isParentX at HPar
  icases HPar with ⟨-, -, -, -, #HInner⟩
  iunfold _root_.Perennial.context.innerCancelCtxX at HInner
  icases HInner with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, #Hs, #Hw⟩
  unfold _root_.Perennial.context.innerCancelCtxX
  iexists pc, Pp, Xp
  iframe Hc Hs Hw
  iapply _root_.Perennial.context.ctxValue_other _ _ _ (v3rpc.ccCtx_notSpecial l)
  imodintro
  iintro %Φ HΦ
  rw [method_unfold (t := go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty) (m := go!"Value")]
  wp_auto
  iapply _root_.Perennial.context.ctxValue_Value _ _ _ $$ [$Pctx $Hpv]
  inext
  iexact HΦ

/-- `v3rpc.innerCancelCtxX_cc` at the context errors. -/
theorem v3rpc.innerCancelCtx_cc (l : Loc) (c1 : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.ccHandle l c1 cd ⊢ _root_.Perennial.context.innerCancelCtx (v3rpc.ccCtx l) cd := by
  iintro H
  ihave #HI := v3rpc.innerCancelCtxX_cc l c1 cd $$ H
  iapply _root_.Perennial.context.innerCancelCtxX_of v3rpc.ctxErrs $$ [] HI
  iapply v3rpc.ctxErrs_sub_std

/-- **The wrapper `l` over `c1` is a parent with `c1`'s description** and the errors `v3rpc.srvErrs`: its
`Deadline` and `Done` are `c1`'s, its `Err` its own, and its innermost `*cancelCtx` `c1`'s, found through its
promoted `Value`. -/
theorem v3rpc.isParentX_cc
    (wp_Err : v3rpc.cancellableContext.Err.spec (GF := GF) (hG := hG))
    (l : Loc) (c1 : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.ccHandle l c1 cd ⊢
      _root_.Perennial.context.isParentX v3rpc.srvErrs (levelTok v3rpc.ctxErrLvl) (v3rpc.ccCtx l) cd := by
  iintro ⟨#Hpkg, #Hh⟩
  ihave #Hh' := Hh
  iunfold v3rpc.ccHandle at Hh'
  icases Hh' with ⟨%c, %γ, %cancel, %e, %γp, -, -, #Hf, -, -, #HcX, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  iunfold _root_.Perennial.context.isContextX at HcX
  icases HcX with ⟨-, #HPar⟩
  iunfold _root_.Perennial.context.isParentX at HPar
  icases HPar with ⟨#HDeadline, #HDone, -, -, -⟩
  unfold _root_.Perennial.context.isParentX
  isplitl []
  · iunfold _root_.Perennial.context.deadlineSpec at HDeadline
    unfold _root_.Perennial.context.deadlineSpec
    imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty) (m := go!"Deadline")]
    wp_auto
    iapply HDeadline $$ []
    · itrivial
    inext
    iexact HΦ
  isplitl []
  · iunfold _root_.Perennial.context.doneSpec at HDone
    unfold _root_.Perennial.context.doneSpec
    imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty) (m := go!"Done")]
    wp_auto
    iapply HDone $$ []
    · itrivial
    inext
    iexact HΦ
  isplitl []
  · imodintro
    iintro %Φ #Hcl Htok HΦ
    iapply wp_Err l c1 cd true $$ [Htok]
    · iframe #; iframe
      simp only [↓reduceIte]
      iexact Hcl
    inext
    iintro %err ⟨Htok, Hp⟩
    simp only [↓reduceIte]
    icases Hp with ⟨%Hty, #He⟩
    iapply HΦ $$ %err %Hty [] Htok
    simp only [v3rpc.srvErrs]; iexact He
  isplitl []
  · ipureintro
    unfold _root_.Perennial.context.stopCtx.ty
    intro h; cases h
  ihave #HI := v3rpc.innerCancelCtxX_cc l c1 cd $$ [Hpkg Hh]
  · iframe #
  ihave #Hsub := v3rpc.ctxErrs_sub_srv (GF := GF)
  iapply _root_.Perennial.context.innerCancelCtxX_mono _ _ _ cd cd.PDone $$ Hsub [] HI
  iintro !> H; iexact H

/-- **The wrapper's errors are context errors or etcd's no-leader error, and its causes context errors**
(`v3rpc.ctxCauseOk`; k8s 7f-4, Addendum T-k). -/
theorem v3rpc.ctxCauseOk_cc
    (wp_Err : v3rpc.cancellableContext.Err.spec (GF := GF) (hG := hG))
    (l : Loc) (c1 : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.ccHandle l c1 cd ⊢ v3rpc.ctxCauseOk (v3rpc.ccCtx l) := by
  iintro ⟨#Hpkg, #Hh⟩
  unfold v3rpc.ctxCauseOk
  iexists cd
  isplitl []
  · iapply v3rpc.isParentX_cc wp_Err l c1 cd; iframe #
  unfold _root_.Perennial.context.errSpecX
  imodintro
  iintro %Φ Htok HΦ
  iapply wp_Err l c1 cd false $$ [Htok]
  · iframe #; iframe
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  inext
  iintro %err ⟨Htok, He⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iapply HΦ $$ %err [He] Htok
  simp only [v3rpc.srvErrs]; iexact He

/-- **The wrapper is a weak context** (see the file header). -/
theorem v3rpc.srvCtxWeak_cc
    (wp_Err : v3rpc.cancellableContext.Err.spec (GF := GF) (hG := hG))
    (l : Loc) (c1 : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.ccHandle l c1 cd ⊢ srvCtxWeak (v3rpc.ccCtx l) cd := by
  iintro ⟨#Hpkg, #Hh⟩
  ihave #Hh' := Hh
  iunfold v3rpc.ccHandle at Hh'
  icases Hh' with ⟨%c, %γ, %cancel, %e, %γp, -, -, #Hf, -, #Hctx, -⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hctx' := Hctx
  iunfold context.isContext at Hctx'
  iunfold context.isContextDef at Hctx'
  icases Hctx' with ⟨#HDeadline, #HDone, -, #HValue, -, #HDoneFresh, -, #Hcci, -⟩
  unfold srvCtxWeak
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty)]
    wp_auto
    iapply HDeadline $$ []
    · itrivial
    inext
    iexact HΦ
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty)]
    wp_auto
    iapply HDone $$ []
    · itrivial
    inext
    iexact HΦ
  isplitl []
  · imodintro
    iintro %Φ Htok HΦ
    iapply wp_Err l c1 cd false $$ [Htok]
    · iframe #; iframe
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    inext
    iintro %err ⟨Htok, -⟩
    iapply HΦ $$ Htok
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.cancellableContext.ty)]
    wp_auto
    iapply HValue $$ []
    · itrivial
    inext
    iexact HΦ
  isplitl []
  · imodintro
    iintro %Φ #Hcl Htok HΦ
    iapply wp_Err l c1 cd true $$ [Htok]
    · iframe #; iframe
      simp only [↓reduceIte]
      iexact Hcl
    inext
    iintro %err ⟨Htok, Hp⟩
    simp only [↓reduceIte]
    icases Hp with ⟨%Hty, #He⟩
    iapply HΦ $$ [] He Htok
    ipureintro; exact context.isTypedErr_ne_nil Hty
  isplitl []
  · iexact HDoneFresh
  isplitl []
  · isplitl []
    · ipureintro
      unfold _root_.Perennial.context.stopCtx.ty
      intro h; cases h
    · imodintro
      iintro %ch %cch %Φ #Hd #Hcch %hne HΦ
      ihave #HP := v3rpc.isParentX_cc wp_Err l c1 cd $$ [Hpkg Hh]
      · iframe #
      iunfold _root_.Perennial.context.isParentX at HP
      icases HP with ⟨-, #HDone', -, -, -⟩
      ihave #HI := v3rpc.innerCancelCtx_cc l c1 cd $$ [Hpkg Hh]
      · iframe #
      iunfold _root_.Perennial.context.doneSpec at HDone'
      iapply _root_.Perennial.context.wp_parentCancelCtx_inner_of
        _root_.Perennial.sync.atomic.Value.wp_Load (v3rpc.ccCtx l) cd ch cch hne $$ []
      · iframe #
      inext
      iintro %p %γp' %Pp #Hp -
      iapply HΦ
      unfold _root_.Perennial.context.isCancelCtx
      iexists _, _
      iexact Hp
  · iexact Hcci

end laws

end EtcdGrove
end Perennial
