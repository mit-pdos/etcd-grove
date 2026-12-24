/-
`strconv.ParseUint` in base 0 (see its spec).
-/
module

public import Spec.strconv.ParseUintBase0
public import Spec.internal.strconv.ParseUintAtBase0
public import Perennial.Proof.ProofPrelude

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strconv.Assumptions]

theorem strconv.ParseUint.wp_proofBase0
    (wp_ParseUint : internal.strconv.ParseUint.specAtBase0 (GF := GF) (hG := hG)) :
    strconv.ParseUint.specBase0 (GF := GF) (hG := hG) := by
  intro n
  wp_start
  wp_auto
  wp_apply wp_ParseUint n
  iapply HΦ
  itrivial

end proof

end Perennial
