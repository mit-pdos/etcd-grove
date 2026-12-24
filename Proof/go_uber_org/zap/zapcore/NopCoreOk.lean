/-
zapcore's `nopCore` meets the core contract at every level (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.zapcore.CoreOk

@[expose] public section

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

theorem zapcore.nopCore_coreOk (m : Int) :
    ⊢ zapcore.coreOk (GF := GF) m
      (interface.mkOk zap.zapcore.nopCore.ty #zap.zapcore.nopCore.mk) := by
  unfold zapcore.coreOk
  iexists _
  isplitr
  · ipureintro; rfl
  isplitl []
  · iintro %lvl !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    ipureintro; intro h; cases h
  · iintro %ent !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    ileft; ipureintro; rfl

end proof

end EtcdGrove
end Perennial
