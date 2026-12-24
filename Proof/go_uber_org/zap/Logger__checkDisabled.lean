/-
Proof of `Spec/go_uber_org/zap/Logger__checkDisabled.lean` over zap's code: `if lvl < zapcore.DPanicLevel &&
!log.core.Enabled(lvl) { return nil }` (zap v1.28.0 `logger.go:322-343`); the core's `Enabled` is false below its threshold.
-/
module

public import Spec.go_uber_org.zap.Logger__checkDisabled
public import Proof.go_uber_org.zap.PkgInit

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
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.Logger.check.wp_proofDisabled : zap.Logger.check.specDisabled (GF := GF) (hG := hG) := by
  intro m B l w msg hw hw3
  wp_start as ⟨%Hnn, #Hl⟩
  unfold zap.loggerB
  icases Hl with ⟨⟨%co, %mc, #Hcore, #Hcok, %Hm, -⟩, -⟩
  ihave %Hci : (iprop(⌜∃ ci : GoInterfaceOk, co = GoInterface.ok ci⌝) : IProp GF) $$ []
  · unfold zapcore.coreOk
    icases Hcok with ⟨%ci, %hci, -⟩
    ipureintro; exact ⟨ci, hci⟩
  obtain ⟨ci, rfl⟩ := Hci
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  have hlt : sint.Z w < sint.Z (W8 3) := by word
  rw [decide_eq_true hlt]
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
