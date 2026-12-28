/-
Proof of `Spec/k8s_io/klog/v2/init__0.lean`, over the translated body (2026-12-28): the flags' specs at a zero `FlagSet`
(`flag.ownFlagSet_zero`), and klog's own flag types as flag values (`FlagValues.lean`).
-/
module

public import Spec.k8s_io.klog.v2.init__0
public import Spec.k8s_io.klog.v2.loggingT__setVState
public import Spec.k8s_io.klog.v2.newFlushDaemon
public import Spec.flag.FlagSet__StringVar
public import Spec.flag.FlagSet__Uint64Var
public import Spec.flag.FlagSet__BoolVar
public import Spec.flag.FlagSet__Var
public import Proof.flag.ZeroFlagSet
public import Proof.k8s_io.klog.v2.FlagValues
public import Perennial.Proof.sync.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

theorem klog.init_0.wp_proof
    (wp_setVState : klog.loggingT.setVState.spec (GF := GF) (hG := hG))
    (wp_newFlushDaemon : klog.newFlushDaemon.spec (GF := GF) (hG := hG))
    (wp_LevelString : klog.Level.String.spec (GF := GF) (hG := hG))
    (wp_severityString : klog.severityValue.String.spec (GF := GF) (hG := hG))
    (wp_moduleString : klog.moduleSpec.String.spec (GF := GF) (hG := hG))
    (wp_traceString : klog.traceLocation.String.spec (GF := GF) (hG := hG))
    (wp_StringVar : flag.FlagSet.StringVar.spec (GF := GF) (hG := hG))
    (wp_Uint64Var : flag.FlagSet.Uint64Var.spec (GF := GF) (hG := hG))
    (wp_BoolVar : flag.FlagSet.BoolVar.spec (GF := GF) (hG := hG))
    (wp_VarText : flag.FlagSet.Var.specText (GF := GF) (hG := hG)) :
    klog.init_0.spec (GF := GF) (hG := hG) := by
  wp_start as ⟨Hlogging, Hcl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hconv : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  iStructNamed Hlogging
  iStructNamed settings
  iStructNamed loggerOptions
  ihave Hfs := flag.ownFlagSet_zero _ $$ Hcl
  iapply fupd_wp
  imod sync.init_Mutex iprop(True) ⊤ _ $$ mu [] with ⟨%γ, #Hmutex⟩
  · inext; itrivial
  imodintro
  try wp_auto
  wp_apply wp_setVState _ _ _ _ slice.nil $$ [$verbosity $filterLength] as ⟨verbosity, filterLength⟩
  try wp_auto
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp) $$ [$Hfs $logDir] as ⟨Hfs, logDir⟩
  try wp_auto
  wp_apply wp_StringVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $logFile] as ⟨Hfs, logFile⟩
  try wp_auto
  wp_apply wp_Uint64Var _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $logFileMaxSizeMB] as ⟨Hfs, logFileMaxSizeMB⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $toStderr] as ⟨Hfs, toStderr⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $alsoToStderr] as ⟨Hfs, alsoToStderr⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $legacyStderrThresholdBehavior] as ⟨Hfs, legacyStderrThresholdBehavior⟩
  try wp_auto
  wp_apply wp_VarText _ _ (flag.ptrValue k8s_io.klog.v2.Level.ty _) _ _ (fun _ => True) _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs verbosity] as %_ ⟨-, Hfs, verbosity⟩
  · isplitr
    · iapply klog.Level.isFlagValue
    iframe verbosity
    iapply (klog.Level.valueText wp_LevelString _ _) $$ Hconv
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $addDirHeader] as ⟨Hfs, addDirHeader⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $skipHeaders] as ⟨Hfs, skipHeaders⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $oneOutput] as ⟨Hfs, oneOutput⟩
  try wp_auto
  wp_apply wp_BoolVar _ _ _ _ _ _ _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs $skipLogHeaders] as ⟨Hfs, skipLogHeaders⟩
  try wp_auto
  wp_apply wp_VarText _ _ (flag.ptrValue k8s_io.klog.v2.severityValue.ty _) _ _ (fun _ => True) _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs stderrThreshold] as %_ ⟨-, Hfs, stderrThreshold⟩
  · isplitr
    · iapply klog.severityValue.isFlagValue
    iframe stderrThreshold
    iapply (klog.severityValue.valueText wp_severityString _ _) $$ Hconv
  try wp_auto
  wp_apply wp_VarText _ _ (flag.ptrValue k8s_io.klog.v2.severityValue.ty _) _ _ (fun _ => True) _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs alsologtostderrthreshold] as %_ ⟨-, Hfs, alsologtostderrthreshold⟩
  · isplitr
    · iapply klog.severityValue.isFlagValue
    iframe alsologtostderrthreshold
    iapply (klog.severityValue.valueText wp_severityString _ _) $$ Hconv
  try wp_auto
  wp_apply wp_VarText _ _ (flag.ptrValue k8s_io.klog.v2.moduleSpec.ty _) _ _ (fun _ => True) _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs vmodule] as %_ ⟨-, Hfs, vmodule⟩
  · isplitr
    · iapply klog.moduleSpec.isFlagValue
    iframe vmodule
    iapply (klog.moduleSpec.valueText wp_moduleString _ _ _) $$ [$Hmutex $Hsync $Hbytes]
  try wp_auto
  wp_apply wp_VarText _ _ (flag.ptrValue k8s_io.klog.v2.traceLocation.ty _) _ _ (fun _ => True) _ (by unfold flag.nameOk; decide) (by simp [flag.FlagSetSt.add]) $$ [$Hfs traceLocation] as %_ ⟨-, Hfs, traceLocation⟩
  · isplitr
    · iapply klog.traceLocation.isFlagValue
    iframe traceLocation
    iapply (klog.traceLocation.valueText wp_traceString _ _ _ _) $$ [$Hmutex $Hsync $Hfmt]
  try wp_auto
  wp_apply wp_newFlushDaemon as %fd -
  try wp_auto
  iapply HΦ
  iframe verbosity
  isplitl [filterLength]
  · have h0 : W32 (sint.Z (0 : w64)) = W32 0 := by decide
    rw [← h0]
    iexact filterLength
  isplitl [logger]
  · iexact logger
  isplitl [contextualLogger]
  · iexact contextualLogger
  isplitl [filter]
  · iexact filter
  iframe skipHeaders addDirHeader toStderr legacyStderrThresholdBehavior
  iexact traceLocation

end proof

end EtcdGrove
end Perennial
