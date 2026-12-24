/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Formatter__FormatStack.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatStack
public import Spec.go_uber_org.zap.internal.stacktrace.Stack__Next
public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatFrame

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

theorem zap.stacktrace.Formatter.FormatStack.wp_proof
    (wp_Next : zap.stacktrace.Stack.Next.spec (GF := GF) (hG := hG))
    (wp_FormatFrame : zap.stacktrace.Formatter.FormatFrame.spec (GF := GF) (hG := hG)) :
    zap.stacktrace.Formatter.FormatStack.spec (GF := GF) (hG := hG) := by
  intro sf b st ne
  wp_start as ⟨Hsf, Hb, Hs⟩
  wp_auto
  wp_apply wp_Next $$ [$Hs] as %fr %m Hs
  try wp_auto
  ihave Hloop : (∃ (ne' : Bool) (fr' : runtime.Frame) (m' : Bool), "Hsf" ∷ sf ↦ (zap.internal.stacktrace.Formatter.mk b ne') ∗
      "Hb" ∷ zap.ownBuffer b ∗ "Hs" ∷ zap.ownStack st ∗ "frame" ∷ frame_ptr ↦ fr' ∗ "more" ∷ more_ptr ↦ m' : IProp GF)
      $$ [Hsf Hb Hs frame more]
  · iexists _, _, _
    iframe
  wp_for Hloop
  cases m'
  · have hf : decide ((#false : val) = #true) = false := by
      rw [decide_eq_false_iff_not]; intro h; exact absurd (go.intoVal_inj h) (by decide)
    rw [hf]
    simp only [Bool.false_eq_true, decide_true, ↓reduceIte]
    try wp_auto
    iapply HΦ
    iframe Hb Hs
    iexists _; iexact Hsf
  · simp only [decide_true, ↓reduceIte]
    try wp_auto
    wp_apply wp_FormatFrame $$ [$Hsf $Hb] as ⟨⟨%ne2, Hsf⟩, Hb⟩
    try wp_auto
    wp_for_post
    wp_apply wp_Next $$ [$Hs] as %fr2 %m2 Hs
    try wp_auto
    iframe
    iexists _, _, _
    iframe

end proof

end EtcdGrove
end Perennial
