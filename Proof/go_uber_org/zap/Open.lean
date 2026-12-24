/-
Proof of `Spec/go_uber_org/zap/Open.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.Open
public import Spec.go_uber_org.zap.open
public import Spec.go_uber_org.zap.CombineWriteSyncers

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

theorem zap.Open.wp_proofStderr
    (wp_open : zap.open.specStderr (GF := GF) (hG := hG))
    (wp_Combine : zap.CombineWriteSyncers.specOne (GF := GF) (hG := hG)) :
    zap.Open.specStderr (GF := GF) (hG := hG) := by
  intro ps dq
  wp_start as ⟨#Hso, Hps⟩
  try wp_auto
  wp_apply wp_open $$ [Hps] as %s %cl %w ⟨Hs, %Hw, Hps⟩
  · iframe; try iframe #
  try wp_auto
  have hw : w.ty ≠ go.GoType.PointerType zap.zapcore.lockedWriteSyncer.ty := by
    obtain ⟨f, hf⟩ := Hw
    injection hf with hf
    subst hf
    intro h
    simp only [zap.nopCloserSink.ty] at h
    cases h
  wp_apply wp_Combine _ _ hw $$ [$Hs] as %l Hl
  try wp_auto
  iapply HΦ
  iframe
  ipureintro; exact ⟨rfl, w, rfl, Hw⟩

end proof

end EtcdGrove
end Perennial
