/-
Proof of `Spec/go_uber_org/zap/Stack.lean` over zap's code (p2-su-zapfatal, 2026-12-24; until then the axiom
`zap.Stack.implOk` of an `opaque` body).
-/
module

public import Spec.go_uber_org.zap.Stack
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.internal.stacktrace.Take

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

theorem zap.Stack.wp_proof (wp_Take : zap.stacktrace.Take.spec (GF := GF) (hG := hG)) :
    zap.Stack.spec (GF := GF) (hG := hG) := by
  intro k
  wp_start
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wp_Take as %s -
  try wp_auto
  wp_func_call
  wp_call
  wp_auto
  iapply HΦ
  ipureintro; simp [zapcore.plainField, zapcore.plainTypes]

end proof

end EtcdGrove
end Perennial
