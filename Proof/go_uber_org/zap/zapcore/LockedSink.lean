/-
zap's `lockedWriteSyncer` (`zapcore/write_syncer.go`) over its real `Write` and `Sync`: a lock around a sink is a sink
(`zapcore.errSinkOk`). p2-su-zap v2, 2026-12-24.
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreWrites
public import Proof.go_uber_org.zap.PkgInit
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.zapcore.Assumptions]

/-- A new `lockedWriteSyncer` around the sink `w` is a sink. -/
theorem zapcore.lockedWriteSyncer_errSinkOk
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (l : Loc) (v : zap.zapcore.lockedWriteSyncer) (w : GoInterfaceOk)
    (hv : v.Mutex' = zero_val sync.Mutex) (hw : v.ws' = GoInterface.ok w) :
    isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap.zapcore ∗ l ↦ v ∗ zapcore.errSinkOk (GoInterface.ok w) ⊢ |={⊤}=>
      zapcore.errSinkOk (GF := GF) (interface.mkOk (go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty) #l) := by
  iintro ⟨#Hpkg, Hl, #Hw⟩
  iStructNamed Hl
  rw [hv, hw]
  ipersist ws
  imod sync.init_Mutex iprop(True) ⊤ _ $$ Mutex [] with ⟨%γ, #Hmu⟩
  · itrivial
  imodintro
  iapply zapcore.errSinkOk_intro
  isplit
  · imodintro
    unfold fmt.writeSpec
    iintro %sl %bs %Φ - Hsl HΦ
    wp_method_call
    wp_call
    wp_auto
    wp_apply (wp_Lock γ _ iprop(True)) $$ [$Hmu] as ⟨Hlk, -⟩
    try wp_auto
    icases zapcore.errSink_Write $$ Hw with #HWrite
    unfold fmt.writeSpec
    wp_apply HWrite $$ [] Hsl as %n %err Hsl #Herr
    try wp_auto
    wp_apply (wp_Unlock γ _ iprop(True)) $$ [Hlk]
    · iframe #; iframe; try itrivial
    try wp_auto
    iapply HΦ $$ Hsl
    iexact Herr
  · iintro !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    wp_apply (wp_Lock γ _ iprop(True)) $$ [$Hmu] as ⟨Hlk, -⟩
    try wp_auto
    icases zapcore.errSink_Sync $$ Hw with #HSync
    wp_apply HSync as %err -
    try wp_auto
    wp_apply (wp_Unlock γ _ iprop(True)) $$ [Hlk]
    · iframe #; iframe; try itrivial
    try wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
