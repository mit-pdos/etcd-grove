/- Lean-first (no Rocq counterpart).

The proof of `log.PrintfOk.spec` (`Chord/Spec/log/PrintfOk.lean`): the model does nothing, as
Perennial's `log.Printf.wp_proof`.
-/
module

public import Chord.Spec.log.PrintfOk

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

theorem log.PrintfOk.wp_proof : log.PrintfOk.spec (GF := GF) (hG := hG) := by
  intro msg arg xs dq
  wp_start as ⟨Hsl, -⟩
  wp_end

end proof

end Perennial
