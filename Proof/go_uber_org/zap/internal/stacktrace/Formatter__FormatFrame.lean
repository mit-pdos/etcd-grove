/-
Proof of `Spec/go_uber_org/zap/internal/stacktrace/Formatter__FormatFrame.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.internal.stacktrace.Formatter__FormatFrame
public import Batteries.Tactic.PermuteGoals
public import Spec.go_uber_org.zap.buffer.Buffer__AppendByte
public import Spec.go_uber_org.zap.buffer.Buffer__AppendString
public import Spec.go_uber_org.zap.buffer.Buffer__AppendInt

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

theorem zap.stacktrace.Formatter.FormatFrame.wp_proof
    (wp_AppendByte : zap.buffer.Buffer.AppendByte.spec (GF := GF) (hG := hG))
    (wp_AppendString : zap.buffer.Buffer.AppendString.spec (GF := GF) (hG := hG))
    (wp_AppendInt : zap.buffer.Buffer.AppendInt.spec (GF := GF) (hG := hG)) :
    zap.stacktrace.Formatter.FormatFrame.spec (GF := GF) (hG := hG) := by
  intro sf b ne fr
  wp_start as ⟨Hsf, Hb⟩
  wp_auto
  cases ne
  on_goal 2 =>
    wp_auto
    wp_apply wp_AppendByte $$ [$Hb] as Hb
  all_goals
    try wp_auto
    wp_apply wp_AppendString $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_AppendByte $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_AppendByte $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_AppendString $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_AppendByte $$ [$Hb] as Hb
    try wp_auto
    wp_apply wp_AppendInt $$ [$Hb] as Hb
    try wp_auto
    iapply HΦ
    iframe Hb
    iexists _; iexact Hsf

end proof

end EtcdGrove
end Perennial
