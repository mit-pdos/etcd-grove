/-
The proof of `Setting.IncNonDefault.spec` (`Spec/internal/godebug/Setting__IncNonDefault.lean`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.internal.godebug.Setting__IncNonDefault

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.godebug

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.godebug.Assumptions]

theorem Setting.IncNonDefault.wp_proof :
    Setting.IncNonDefault.spec (GF := GF) (hG := hG) := by
  intro s name hn
  wp_start as #Hname
  wp_auto
  rcases hn with rfl | rfl
  all_goals
    wp_auto
    iapply HΦ
    itrivial

end proof

end internal.godebug
end Perennial
