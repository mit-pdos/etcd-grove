/- Lean-first (no Rocq counterpart).

The proof of `encoding.binary.intDataSize.spec` (`Chord/Spec/encoding/binary/intDataSize.lean`):
the type switch's earlier cases fail, `uint16`'s gives 2.
-/
module

public import Chord.Spec.encoding.binary.intDataSize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open encoding.binary
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.binary.Assumptions]

theorem encoding.binary.intDataSize.wp_proof :
    encoding.binary.intDataSize.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
