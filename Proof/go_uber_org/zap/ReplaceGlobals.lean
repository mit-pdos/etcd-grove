/-
Proof of `Spec/go_uber_org/zap/ReplaceGlobals.lean`: the two stores under `_globalMu`, whose guard is in zap's package fact. The function returned is
built, not called. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Spec.go_uber_org.zap.ReplaceGlobals
public import Spec.go_uber_org.zap.Logger__Sugar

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
variable [package_sem : go_uber_org.zap.Assumptions]

theorem zap.ReplaceGlobals.wp_proof (wp_Sugar : zap.Logger.Sugar.spec (GF := GF) (hG := hG)) :
    zap.ReplaceGlobals.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as #Hl
  ihave ⟨-, #Hinv⟩ := go_uber_org.zap.isInit_access $$ Hpkg
  iunfold zap.globalsInv at Hinv
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply _root_.Perennial.sync.RWMutex.wp_Lock_guard _ zap.globalLoggers $$ [] as ⟨Hlk, HP⟩
  · iframe #
  try wp_auto
  iunfold zap.globalLoggers at HP
  icases HP with ⟨%l0, %s0, HL, HS, -, -⟩
  try wp_auto
  ihave #HlN := zapLoggerOk_N l $$ Hl
  wp_apply wp_Sugar l $$ HlN as %s #Hs
  try wp_auto
  wp_apply _root_.Perennial.sync.RWMutex.wp_Unlock_guard _ zap.globalLoggers $$ [Hlk HL HS]
  · iframe Hlk
    inext
    unfold zap.globalLoggers
    iexists l, s
    iframe HL HS
    iframe #
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
