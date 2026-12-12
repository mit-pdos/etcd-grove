/- Lean-first (no Rocq counterpart).

The proof of `chordnet.VnodeId.spec`: `sha1.New`, two writes, `Sum(nil)`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.VnodeId
public import Chord.Spec.crypto.sha1.New
public import Chord.Spec.crypto.sha1.digest__Sum
public import Perennial.Spec.crypto.sha1.digest__Write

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

theorem VnodeId.wp_proof
    (wp_New : crypto.sha1.New.spec (GF := GF) (hG := hG))
    (wp_Write : crypto.sha1.digest.Write.spec (GF := GF) (hG := hG))
    (wp_Sum : crypto.sha1.digest.Sum.spec (GF := GF) (hG := hG)) :
    VnodeId.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
