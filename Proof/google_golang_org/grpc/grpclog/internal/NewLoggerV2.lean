/-
Proof of `Spec/google_golang_org/grpc/grpclog/internal/NewLoggerV2.lean`: two `combineLoggers`, four `log.New`. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Spec.google_golang_org.grpc.grpclog.internal.NewLoggerV2
public import Spec.google_golang_org.grpc.grpclog.internal.combineLoggers
public import Perennial.Spec.log.New

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.grpclog.internal.Assumptions]

theorem grpclog.internal.NewLoggerV2.wp_proof
    (wp_combineLoggers : grpclog.internal.combineLoggers.spec (GF := GF) (hG := hG))
    (wp_New : _root_.Perennial.log.New.spec (GF := GF) (hG := hG)) :
    grpclog.internal.NewLoggerV2.spec (GF := GF) (hG := hG) := by
  intro infoW warningW errorW c
  wp_start as ⟨#Hi, #Hw, #He⟩
  wp_auto
  cases hj : c.FormatJSON'
  all_goals
    try wp_auto
    wp_apply wp_combineLoggers infoW warningW $$ [] as %w1 #H1
    · iframe #
    try wp_auto
    wp_apply wp_combineLoggers errorW w1 $$ [] as %w2 #H2
    · iframe #
    try wp_auto
    wp_apply wp_New as %l1 -
    try wp_auto
    wp_apply wp_New as %l2 -
    try wp_auto
    wp_apply wp_New as %l3 -
    try wp_auto
    wp_apply wp_New as %l4 -
    try wp_auto
    wp_apply (wp_slice_literal (l := [l1, l2, l3, l4])); isplitr; (· ipureintro; rfl); iintro %sm -
    try wp_auto
    wp_alloc lt as Hlt
    try wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
