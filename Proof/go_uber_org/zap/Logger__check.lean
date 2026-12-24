/-
Proof of `Spec/go_uber_org/zap/Logger__check.lean` (zap-z1, 2026-11-23; until then the trust-boundary axiom of zap's leveled
logging): the case of `Logger.check.specAny` below `DPanicLevel` on a `zapLoggerOk` logger (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.Logger__check
public import Spec.go_uber_org.zap.Logger__checkAny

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

theorem zap.Logger.check.wp_proof
    (wp_check : zap.Logger.check.specAny (GF := GF) (hG := hG)) :
    zap.Logger.check.spec (GF := GF) (hG := hG) := by
  intro l lvl msg
  iintro %Φ ⟨#Hpkg, #Hok, %Hlvl⟩ HΦ
  obtain ⟨w, rfl, hw⟩ := Hlvl
  unfold zapLoggerOk zapLoggerAt
  icases Hok with ⟨%Hnn, #Hl⟩
  wp_apply wp_check 2 (2 ^ 40) l w msg (Or.inl hw) $$ [] as %ce Hce
  · iframe #
    ipureintro; exact Hnn
  iapply HΦ
  icases Hce with (%h | ⟨-, Hce⟩)
  · ileft; ipureintro; exact h.1
  iright
  unfold zapcore.zapEntry
  iexists msg
  rw [zap.levelHook, ite_eq_right (by rintro rfl; revert hw; decide),
    ite_eq_right (by rintro rfl; revert hw; decide)]
  iexact Hce

end proof

end EtcdGrove
end Perennial
