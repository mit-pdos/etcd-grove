/-
Proof of `Spec/go_uber_org/zap/zapcore/NewJSONEncoder.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.zapcore.NewJSONEncoder
public import Spec.go_uber_org.zap.zapcore.newJSONEncoder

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

theorem zapcore.NewJSONEncoder.wp_proof
    (wp_new : zapcore.newJSONEncoder.spec (GF := GF) (hG := hG)) :
    zapcore.NewJSONEncoder.spec (GF := GF) (hG := hG) := by
  intro cfg
  wp_start
  try wp_auto
  wp_apply wp_new as %e ⟨-, #He⟩
  try wp_auto
  iapply HΦ
  iexact He

end proof

end EtcdGrove
end Perennial
