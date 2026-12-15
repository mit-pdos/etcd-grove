/- The index and prefix keys read by simple-token assignment in WithRoot. -/
module
public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRootOn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

abbrev indexKey : GoInterfaceOk := ⟨AuthenticateParamIndex.ty, #(zero_val AuthenticateParamIndex)⟩
abbrev prefixKey : GoInterfaceOk :=
  ⟨AuthenticateParamSimpleTokenPrefix.ty, #(zero_val AuthenticateParamSimpleTokenPrefix)⟩

theorem indexKey_comparable : reflect.comparableN 1 indexKey.ty = some true := by
  have hu : underlying AuthenticateParamIndex.ty =
      go.StructType AuthenticateParamIndex.fields := go.is_underlying
  have hf : AuthenticateParamIndex.fields = [] := by unfold AuthenticateParamIndex.fields; rfl
  have hm : go.layoutModelled AuthenticateParamIndex.ty = false := by
    unfold AuthenticateParamIndex.ty; decide
  simp [indexKey, reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem prefixKey_comparable : reflect.comparableN 1 prefixKey.ty = some true := by
  have hu : underlying AuthenticateParamSimpleTokenPrefix.ty =
      go.StructType AuthenticateParamSimpleTokenPrefix.fields := go.is_underlying
  have hf : AuthenticateParamSimpleTokenPrefix.fields = [] := by
    unfold AuthenticateParamSimpleTokenPrefix.fields; rfl
  have hm : go.layoutModelled AuthenticateParamSimpleTokenPrefix.ty = false := by
    unfold AuthenticateParamSimpleTokenPrefix.ty; decide
  simp [prefixKey, reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem root_assignValues (parent : GoInterfaceOk) (qi qp : Loc) (pre : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      context.vctxField qi ↦□ GoInterface.ok parent ∗
      structFieldRef context.valueCtx go!"key" qi ↦□ GoInterface.ok indexKey ∗
      structFieldRef context.valueCtx go!"val" qi ↦□ interface.mkOk go.uint64 #(W64 0) ∗
      context.vctxField qp ↦□ GoInterface.ok (rootCtxAt qi) ∗
      structFieldRef context.valueCtx go!"key" qp ↦□ GoInterface.ok prefixKey ∗
      structFieldRef context.valueCtx go!"val" qp ↦□ interface.mkOk go.string #pre ⊢
      assignValues (rootCtxAt qp) (W64 0) pre := by
  iintro ⟨#Hpkg, #Hci, #Hki, #Hvi, #Hcp, #Hkp, #Hvp⟩
  have hne : indexKey.ty ≠ prefixKey.ty := by
    simp [indexKey, prefixKey, AuthenticateParamIndex.ty, AuthenticateParamSimpleTokenPrefix.ty]
  have hh : GoInterface.ok indexKey ≠ GoInterface.ok prefixKey :=
    fun he => hne (congrArg GoInterfaceOk.ty (GoInterface.ok.inj he))
  iunfold assignValues
  isplitl []
  · iintro !> %x %Φ !> - HΦ
    cases x
    iapply context.ctxValue_Value (rootCtxAt qp) (.ok indexKey)
      (· = interface.mkOk go.uint64 #(W64 0)) $$ [] HΦ
    iframe Hpkg
    iapply context.ctxValue_valueCtx qp (rootCtxAt qi) (.ok prefixKey) (interface.mkOk go.string #pre)
    iframe Hcp Hkp Hvp
    isplitl []
    · iapply context.keyEqOk_of_ty_ne
      intro ki kk h1 h2
      simp only [GoInterface.ok.injEq] at h1 h2
      subst h1; subst h2; exact hne
    simp only [hh, ↓reduceIte]
    iapply context.ctxValue_valueCtx qi parent (.ok indexKey) (interface.mkOk go.uint64 #(W64 0))
    iframe Hci Hki Hvi
    isplitl []
    · unfold context.keyEqOk
      iintro !> %ki %kk %Φ' %h HΦ'
      obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
        simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
        simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ'
    · simp only [↓reduceIte]; ipureintro; trivial
  · iintro !> %x %Φ !> - HΦ
    cases x
    iapply context.ctxValue_Value (rootCtxAt qp) (.ok prefixKey)
      (· = interface.mkOk go.string #pre) $$ [] HΦ
    iframe Hpkg
    iapply context.ctxValue_valueCtx qp (rootCtxAt qi) (.ok prefixKey) (interface.mkOk go.string #pre)
    iframe Hcp Hkp Hvp
    isplitl []
    · unfold context.keyEqOk
      iintro !> %ki %kk %Φ' %h HΦ'
      obtain ⟨h1 | h1, -⟩ := h <;> obtain ⟨h1, h2⟩ := h1 <;>
        simp only [GoInterface.ok.injEq] at h1 h2 <;> subst h1 <;> subst h2 <;>
        simp only [_root_.decide_true] <;> wp_auto <;> iexact HΦ'
    · simp only [↓reduceIte]; ipureintro; trivial

end Perennial.EtcdGrove.auth
