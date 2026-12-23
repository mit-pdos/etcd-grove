/-
The proof of `Setting.Value.spec` (`Spec/internal/godebug/Setting__Value.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.internal.godebug.Setting__Value
public import Spec.internal.godebug.modelSetting
public import Spec.syscall.Getenv

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.godebug

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : internal.godebug.Assumptions]

theorem Setting.Value.wp_proof
    (wp_Getenv : EtcdGrove.syscall.Getenv.spec (GF := GF) (hG := hG))
    (wp_modelSetting : modelSetting.spec (GF := GF) (hG := hG)) :
    Setting.Value.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX s name hn
  wp_start as #Hname
  wp_auto
  have h : (decide (name = go!"urlmaxqueryparams") || decide (name = go!"urlstrictcolons")) = true := by
    simpa using hn
  rcases hn with rfl | rfl
  all_goals
    wp_auto
    wp_apply wp_Getenv as %found -
    wp_apply wp_modelSetting as %r -
    iapply HΦ
    itrivial

end proof

end internal.godebug
end Perennial
