/-
`strconv.ParseInt` in base 0 (see its spec).
-/
module

public import Spec.strconv.ParseIntBase0
public import Spec.internal.strconv.ParseIntAtBase0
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

theorem strconv.ParseInt.wp_proofBase0
    (wp_ParseInt : internal.strconv.ParseInt.specAtBase0 (GF := GF) (hG := hG)) :
    strconv.ParseInt.specBase0 (GF := GF) (hG := hG) := by
  intro n hn
  wp_start
  wp_auto
  wp_apply wp_ParseInt n hn
  iapply HΦ
  itrivial

end proof

end Perennial
