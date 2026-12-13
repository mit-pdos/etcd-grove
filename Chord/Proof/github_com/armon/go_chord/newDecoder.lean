/- Lean-first (no Rocq counterpart).

The proof of `newDecoder.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.newDecoder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem newDecoder.wp_proof : newDecoder.spec (GF := GF) (hG := hG) := by
  intro b bs
  wp_start as #Hb
  wp_auto
  iStructNamed «$r0»
  iapply HΦ
  iunfold decAt
  iexists b
  iframe Hb
  iframe b ok


end proof

end github_com.armon.go_chord

end Perennial
