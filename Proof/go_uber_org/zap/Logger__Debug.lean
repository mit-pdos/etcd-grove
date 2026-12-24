/-
Proof of `Spec/go_uber_org/zap/Logger__Debug.lean`: `if ce := log.check(DebugLevel, msg); ce != nil { ce.Write(fields...) }`, over
`check`'s spec below the threshold (a `zapLoggerOk` logger writes nothing below `ErrorLevel`): nothing is written.
Lean-first.
-/
module

public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.Logger__checkDisabled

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

theorem zap.Logger.Debug.wp_proof
    (wp_check : zap.Logger.check.specDisabled (GF := GF) (hG := hG)) :
    zap.Logger.Debug.spec (GF := GF) (hG := hG) := by
  intro l msg fields
  wp_start as #Hl
  unfold zapLoggerOk zapLoggerAt
  icases Hl with ⟨%Hln, #Hl⟩
  wp_auto
  wp_apply wp_check 2 (2 ^ 40) l _ msg (by decide) (by decide) $$ []
  · iframe #
    ipureintro; exact Hln
  -- not enabled: nothing to write
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
