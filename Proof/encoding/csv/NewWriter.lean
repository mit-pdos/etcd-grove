/-
`csv.NewWriter` (see its spec).
-/
module

public import Spec.encoding.csv.NewWriter
public import Spec.bufio.NewWriter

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

theorem csv.NewWriter.wp_proof
    (wp_NewWriter : bufio.NewWriter.spec (GF := GF) (hG := hG)) :
    csv.NewWriter.spec (GF := GF) (hG := hG) := by
  intro wi J Ew sent hwi
  wp_start as ⟨#Hw, HJ⟩
  try wp_auto
  wp_apply wp_NewWriter wi J (fun _ => iprop(True)) Ew sent $$ [$HJ] as %bw Hb
  · iframe Hw
    isplitr
    · ipureintro; exact hwi
    isplitr
    · solve_pkg_init
    · iintro !>
      ipureintro; trivial
  try wp_auto
  iapply HΦ
  unfold csv.ownWriter
  iexists bw
  iframe

end proof

end EtcdGrove
end Perennial
