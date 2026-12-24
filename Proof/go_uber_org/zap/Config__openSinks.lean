/-
Proof of `Spec/go_uber_org/zap/Config__openSinks.lean` over zap's code (p2-su-zap, 2026-12-24).
-/
module

public import Spec.go_uber_org.zap.Config__openSinks
public import Proof.go_uber_org.zap.zapcore.LockedSink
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
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (sink : zap.stderrSinkLaw (GF := GF) (hG := hG)) :
    zap.Config.openSinks.specStderr (GF := GF) (hG := hG) := by
  intro cfg dq dq'
  wp_start as ⟨#Hso, Ho, He⟩
  try wp_auto
  wp_apply wp_Open $$ [Ho] as %l1 %c1 %v1 ⟨Hl1, %Hv1, Ho⟩
  · iframe; try iframe #
  try wp_auto
  wp_apply wp_Open $$ [He] as %l2 %c2 %v2 ⟨Hl, %Hv, He⟩
  · iframe; try iframe #
  iapply wp_fupd
  try wp_auto
  obtain ⟨hm1, w1, hw1, hs1⟩ := Hv1
  obtain ⟨hm2, w2, hw2, hs2⟩ := Hv
  ihave #Hk1 := sink w1 hs1 $$ Hpkg
  ihave #Hk2 := sink w2 hs2 $$ Hpkg
  imod zapcore.lockedWriteSyncer_errSinkOk wp_Lock wp_Unlock l1 v1 w1 hm1 hw1 $$ [Hl1] with #Hws
  · iframe; iframe #; try iPkgInit
  imod zapcore.lockedWriteSyncer_errSinkOk wp_Lock wp_Unlock l2 v2 w2 hm2 hw2 $$ [Hl] with #Hes
  · iframe; iframe #; try iPkgInit
  imodintro
  iapply HΦ
  iframe
  iframe #

end proof

end EtcdGrove
end Perennial
