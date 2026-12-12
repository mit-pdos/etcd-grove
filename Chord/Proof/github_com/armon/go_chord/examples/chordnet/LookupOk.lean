/- Lean-first (no Rocq counterpart).

The proof of `chordnet.LookupOk.spec`: the length checks, then `IsVnode` of each vnode, true by
`vnodePtr (isDeplVnode d)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.LookupOk
public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.IsVnode

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

theorem LookupOk.wp_proof
    (wp_IsVnode : IsVnode.spec (GF := GF) (hG := hG)) :
    LookupOk.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
