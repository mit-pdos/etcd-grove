/-
Proof of `Spec/go_uber_org/zap/zapcore/Lock.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.zapcore.Lock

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

theorem zapcore.Lock.wp_proof : zapcore.Lock.spec (GF := GF) (hG := hG) := by
  intro w hw
  wp_start
  try wp_auto
  try simp only [decide_eq_false hw]
  simp only [ite_eq_right hw]
  try wp_auto
  wp_alloc l as Hl
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
