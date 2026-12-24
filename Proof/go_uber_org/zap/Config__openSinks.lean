/-
Proof of `Spec/go_uber_org/zap/Config__openSinks.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.Config__openSinks
public import Spec.go_uber_org.zap.Open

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

theorem zap.Config.openSinks.wp_proofStderr
    (wp_Open : zap.Open.specStderr (GF := GF) (hG := hG))
    (sink : zap.lockedSinkLaw (GF := GF) (hG := hG)) :
    zap.Config.openSinks.specStderr (GF := GF) (hG := hG) := by
  intro cfg dq dq'
  wp_start as ⟨#Hso, Ho, He⟩
  try wp_auto
  wp_apply wp_Open $$ [Ho] as %l1 %c1 %v1 ⟨-, -, Ho⟩
  · iframe; try iframe #
  try wp_auto
  wp_apply wp_Open $$ [He] as %l2 %c2 %v2 ⟨Hl, %Hv, He⟩
  · iframe; try iframe #
  iapply wp_fupd
  try wp_auto
  imod sink l2 v2 Hv $$ [Hl] with #Hes
  · iframe; iPkgInit
  imodintro
  iapply HΦ
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
