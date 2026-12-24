/-
zapcore's `nopCore` logs nothing at any level (`zapcore.silentAt`): `Enabled` is `false`, `Check` returns its entry argument
(zap v1.28.0 `zapcore/core.go:63-70`).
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

theorem zapcore.nopCore_silentAt (w : w8) :
    ⊢ zapcore.silentAt (GF := GF) w (interface.mkOk zap.zapcore.nopCore.ty #zap.zapcore.nopCore.mk) := by
  unfold zapcore.silentAt
  iexists _
  isplitr
  · ipureintro; rfl
  isplitl []
  · iintro !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    itrivial
  · iintro %ent - !> %Φ - HΦ
    wp_method_call
    wp_call
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
