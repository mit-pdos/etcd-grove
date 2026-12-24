/-
Proof of `Spec/go_uber_org/zap/Config__buildEncoder.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.Config__buildEncoder
public import Spec.go_uber_org.zap.newEncoder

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

theorem zap.Config.buildEncoder.wp_proofJSON
    (wp_new : zap.newEncoder.specJSON (GF := GF) (hG := hG)) :
    zap.Config.buildEncoder.specJSON (GF := GF) (hG := hG) := by
  intro cfg he hc
  wp_start as ⟨#Henc, Htok⟩
  try wp_auto
  rw [he]
  wp_apply wp_new _ hc $$ [Htok] as %e ⟨Htok, #Hje⟩
  · iframe; try iframe #
  try wp_auto
  iapply HΦ
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
