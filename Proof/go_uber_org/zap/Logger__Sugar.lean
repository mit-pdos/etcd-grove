/-
Proof of `Spec/go_uber_org/zap/Logger__Sugar.lean` over zap's code (v1.28.0 `logger.go:146-150`): `clone()`
(the struct loaded whole from `zap.loggerB`'s field points-tos), its `callerSkip` moved by `2`, and a
fresh `SugaredLogger` holding the clone; every field made persistent.
-/
module

public import Spec.go_uber_org.zap.Logger__Sugar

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

theorem zap.Logger.Sugar.wp_proof : zap.Logger.Sugar.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hok
  unfold zapLoggerN zap.loggerB
  icases Hok with ⟨%Hnn, #⟨⟨%co, %mc, #Hcore, #Hcok, %Hmc, #Hwr⟩, #Hdev, ⟨%ac, #Hac⟩, #Hpan, #Hfat, ⟨%nm, #Hname, %Hnm⟩, ⟨%c, #Hclk⟩,
    ⟨%eo, #Heo⟩, ⟨%ast, #Hast⟩, ⟨%k, #Hk⟩⟩⟩
  ihave #Hl : (typedPointsto l (go_uber_org.zap.Logger.mk
      co
      false ac GoInterface.nil GoInterface.nil nm eo ast k
      (interface.mkOk go_uber_org.zap.zapcore.systemClock.ty #c)) DFrac.discard : IProp GF) $$ []
  · iapply typedPointsto_combine _ _ _ Hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe #
  wp_auto
  -- `log.clone()`
  wp_method_call
  wp_call
  iapply wp_fupd
  wp_auto
  ihave %HnnC := typedPointsto_not_null _ _ _ $$ clone
  iStructNamedSuffix clone "C"
  ipersist coreC
  ipersist developmentC
  ipersist addCallerC
  ipersist onPanicC
  ipersist onFatalC
  ipersist nameC
  ipersist clockC
  ipersist errorOutputC
  ipersist addStackC
  ihave #HwrC := zap.writerOk_clone _ l clone_ptr eo ast $$ [$Heo $Hast $errorOutputC $addStackC $Hwr]
  ipersist callerSkipC
  iStructNamedSuffix «$r0» "S"
  ipersist baseS
  imodintro
  iapply HΦ
  unfold zap.sugarOk
  iexists _
  iframe #
  isplitr
  · ipureintro; exact HnnC
  unfold zap.loggerB
  iframe #
  ipureintro
  exact ⟨Hmc, Hnm, c, trivial⟩

end proof

end EtcdGrove
end Perennial
