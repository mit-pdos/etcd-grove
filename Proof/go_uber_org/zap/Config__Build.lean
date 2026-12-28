/- `(zap.Config).Build`: proved over its model (`TrustedCode/go_uber_org/zap.lean`), which calls `NewNop`. Lean-first. -/
module

public import Spec.go_uber_org.zap.Config__Build
public import Spec.go_uber_org.zap.NewNop
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.Config.Build.wp_proof (wp_NewNop : zap.NewNop.spec (GF := GF) (hG := hG)) :
    zap.Config.Build.spec (GF := GF) (hG := hG) := by
  intro cfg opts
  iintro %Φ #Hpkg HΦ
  wp_method_call
  unfold go_uber_org.zap.Config.Build.impl
  rw [show go!"go.uber.org/zap.NewNop" = go_uber_org.zap.NewNop from rfl]
  wp_call
  wp_apply wp_NewNop $$ Hpkg as %l Hl
  iapply HΦ
  iexact Hl

theorem zap.Config.Build.wp_proofE (wp_NewNop : zap.NewNop.specE (GF := GF) (hG := hG)) :
    zap.Config.Build.specE (GF := GF) (hG := hG) := by
  intro cfg opts
  iintro %Φ #Hpkg HΦ
  wp_method_call
  unfold go_uber_org.zap.Config.Build.impl
  rw [show go!"go.uber.org/zap.NewNop" = go_uber_org.zap.NewNop from rfl]
  wp_call
  wp_apply wp_NewNop $$ Hpkg as %l Hl
  iapply HΦ
  iexact Hl

end proof

end EtcdGrove
end Perennial
