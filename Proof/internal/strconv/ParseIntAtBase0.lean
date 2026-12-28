/-
`internal.strconv.ParseInt` in base 0 on the decimal text of a number that is not negative (see its spec): no sign, so
`ParseUint`'s number, which is below the cutoff `1 << 63`.
-/
module

public import Spec.internal.strconv.ParseIntAtBase0
public import Spec.internal.strconv.ParseUintAtBase0
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.ParseInt.wp_proofAtBase0
    (wp_ParseUint : internal.strconv.ParseUint.specAtBase0 (GF := GF) (hG := hG)) :
    internal.strconv.ParseInt.specAtBase0 (GF := GF) (hG := hG) := by
  intro n hn
  have ht : internal.strconv.fmtInt n (W64 10) = internal.strconv.fmtUint n (W64 10) := by
    unfold internal.strconv.fmtInt; rw [ite_eq_right (by omega)]
  obtain ⟨c, cs, hc, hc0⟩ := internal.strconv.fmtUint10_head n
  rw [ht]
  wp_start
  wp_auto
  rw [hc]
  wp_auto
  have h43 : ¬ c = W8 43 := by rintro rfl; revert hc0; decide
  have h45 : ¬ c = W8 45 := by rintro rfl; revert hc0; decide
  rw [decide_eq_false h43]
  wp_auto
  rw [decide_eq_false h45]
  wp_auto
  rw [← hc]
  wp_apply wp_ParseUint n
  have hcut : uint.Z (W64 1 <<< (W64 64 - W64 1)) = 2 ^ 63 := by decide
  rw [decide_eq_false (show ¬ uint.Z (W64 1 <<< (W64 64 - W64 1)) ≤ uint.Z n by rw [hcut]; word)]
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
