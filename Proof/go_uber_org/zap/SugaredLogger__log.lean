/-
Proof of `Spec/go_uber_org/zap/SugaredLogger__log.lean` over zap's code (v1.28.0 `sugar.go:346-357`): `lvl
< DPanicLevel`, and `s.base.Core()` (`logger.go:307-309`) is the base's `nopCore`, whose `Enabled` returns
`false` (zapcore `core.go`): the method returns before `getMessage`.
-/
module

public import Spec.go_uber_org.zap.SugaredLogger__log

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

theorem zap.SugaredLogger.log.wp_proof : zap.SugaredLogger.log.spec (GF := GF) (hG := hG) := by
  intro s lvl template fmtArgs context hlvl
  wp_start as #Hs
  unfold zap.sugarOk zap.loggerB
  icases Hs with ⟨%b, #Hbase, %Hbnn, #⟨⟨%co, %m, #Hcore, #Hcok, %Hm, -⟩, -⟩⟩
  ihave %Hci : (iprop(⌜∃ ci : GoInterfaceOk, co = GoInterface.ok ci⌝) : IProp GF) $$ []
  · unfold zapcore.coreOk
    icases Hcok with ⟨%ci, %hci, -⟩
    ipureintro; exact ⟨ci, hci⟩
  obtain ⟨ci, rfl⟩ := Hci
  wp_auto
  have hlt : sint.Z lvl < sint.Z (W8 3) := by word
  rw [decide_eq_true hlt]
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  icases zapcore.core_wp $$ Hcok with ⟨#HE, -⟩
  wp_apply HE as %en %hen
  cases en
  · wp_auto
    iapply HΦ
    itrivial
  · exfalso
    have := hen rfl
    omega

end proof

end EtcdGrove
end Perennial
