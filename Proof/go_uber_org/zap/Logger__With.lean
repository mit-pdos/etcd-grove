/-
Proof of `Spec/go_uber_org/zap/Logger__With.lean` over zap's code (v1.28.0 `logger.go`): no fields, the logger itself;
otherwise `clone()`, whose core is the `nopCore`'s `With`, itself. Lean-first (discovery, 2026-12-28).
-/
module

public import Spec.go_uber_org.zap.Logger__With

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
variable [package_sem : _root_.Perennial.go_uber_org.zap.Assumptions]

theorem zap.Logger.With.wp_proof : zap.Logger.With.spec (GF := GF) (hG := hG) := by
  intro l sl fs dq
  wp_start as ⟨#Hok, -⟩
  ihave #HokN := Hok
  unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  icases Hok with ⟨%Hnn, #⟨#Hcore, #Hdev, #Hac, #Hpan, #Hfat, ⟨%nm, #Hname, %Hnm⟩, ⟨%c, #Hclk⟩,
    ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, ⟨%k, #Hk⟩⟩⟩
  ihave #Hl : (typedPointsto l (go_uber_org.zap.Logger.mk
      (interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk)
      false false GoInterface.nil GoInterface.nil nm eo ast k
      (interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c)) DFrac.discard : IProp GF) $$ []
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iexact HokN
  -- `log.clone()`
  wp_method_call
  wp_call
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  iStructNamedSuffix clone "C"
  try wp_auto
  -- `nopCore.With`
  wp_method_call
  wp_call
  iapply wp_fupd
  wp_auto
  ipersist coreC
  ipersist developmentC
  ipersist addCallerC
  ipersist onPanicC
  ipersist onFatalC
  ipersist nameC
  ipersist clockC
  ipersist errorOutputC
  ipersist addStackC
  ipersist callerSkipC
  imodintro
  iapply HΦ
  try unfold zapLoggerOk zap.nopLogger zap.nopLoggerB
  isplitr
  · ipureintro; exact HnnC
  imodintro
  iframe #
  ipureintro
  exact ⟨Hnm, c, trivial⟩

end proof

end EtcdGrove
end Perennial
