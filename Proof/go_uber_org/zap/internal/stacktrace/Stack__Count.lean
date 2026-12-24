/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Stack__Count.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Count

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
variable [package_sem : go_uber_org.zap.internal.stacktrace.Assumptions]

theorem zap.stacktrace.Stack.Count.wp_proof :
    zap.stacktrace.Stack.Count.spec (GF := GF) (hG := hG) := by
  intro st
  wp_start as Hs
  unfold zap.ownStack
  icases Hs with ⟨%v, %xs, Hs, Hst, %Hl, Hf⟩
  wp_auto
  try wp_auto
  iapply HΦ
  iexists _, _
  iframe Hs Hst Hf
  ipureintro; exact Hl

end proof

end EtcdGrove
end Perennial
