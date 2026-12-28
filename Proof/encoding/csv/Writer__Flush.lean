/-
`csv.Writer.Flush` (see its spec).
-/
module

public import Spec.encoding.csv.Writer__Flush
public import Spec.bufio.Writer__Flush

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.csv.Assumptions]
variable [bufio_sem : _root_.Perennial.bufio.Assumptions]

theorem csv.Writer.Flush.wp_proof
    (wp_Flush : bufio.Writer.Flush.spec (GF := GF) (hG := hG)) :
    csv.Writer.Flush.spec (GF := GF) (hG := hG) := by
  intro w wi J Ew sent pend err
  wp_start as H
  iunfold csv.ownWriter at H
  icases H with ⟨%bw, Hw, Hb⟩
  try wp_auto
  wp_apply wp_Flush $$ Hb as %e ⟨%k, %hk, Hb⟩
  try wp_auto
  iapply HΦ
  isplitr
  · ipureintro; exact hk.2.1
  unfold csv.ownWriter
  iexists bw
  iframe

end proof

end EtcdGrove
end Perennial
