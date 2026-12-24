/-
Proof of `Spec/go_uber_org/zap/sinkRegistry__newFileSinkFromURL.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.sinkRegistry__newFileSinkFromURL
public import Spec.go_uber_org.zap.sinkRegistry__newFileSinkFromPath
public import Spec.net.url.URL__Port
public import Spec.net.url.URL__Hostname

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

theorem zap.sinkRegistry.newFileSinkFromURL.wp_proofStderr
    (wp_Path : zap.sinkRegistry.newFileSinkFromPath.specStderr (GF := GF) (hG := hG))
    (wp_Port : _root_.Perennial.net.url.URL.Port.spec (GF := GF) (hG := hG))
    (wp_Host : _root_.Perennial.net.url.URL.Hostname.spec (GF := GF) (hG := hG)) :
    zap.sinkRegistry.newFileSinkFromURL.specStderr (GF := GF) (hG := hG) := by
  intro sr u
  wp_start as Hu
  have hp : (_root_.Perennial.net.url.splitHostPortF ([] : GoString)) = ([], []) := by
    unfold _root_.Perennial.net.url.splitHostPortF; decide
  try wp_auto
  wp_apply wp_Port u (DFrac.own 1) zap.stderrURL $$ [Hu] as Hu
  · iframe; try iframe #
  try rw [show zap.stderrURL.Host' = ([] : GoString) from rfl]
  try rw [hp]
  try wp_auto
  wp_apply wp_Host u (DFrac.own 1) zap.stderrURL $$ [Hu] as Hu
  · iframe; try iframe #
  try rw [show zap.stderrURL.Host' = ([] : GoString) from rfl]
  try rw [hp]
  try wp_auto
  wp_apply wp_Path sr as %s %Hs
  try wp_auto
  iapply HΦ
  ipureintro; exact Hs

end proof

end EtcdGrove
end Perennial
