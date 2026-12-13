/- Lean-first (no Rocq counterpart).

The proof of `putInt.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putInt

public import Perennial.Spec.github_com.tchajed.marshal.WriteInt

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

theorem putInt.wp_proof (wp_WriteInt : github_com.tchajed.marshal.WriteInt.spec (GF := GF) (hG := hG)) :
    putInt.spec (GF := GF) (hG := hG) := by
  intro b bs x hb
  wp_start as ⟨Hb, Hc⟩
  wp_auto
  wp_apply wp_WriteInt b x bs hb $$ [Hb Hc] as %b' ⟨Hb, Hc⟩
  · iframe Hb Hc
  iapply HΦ; iframe Hb Hc


end proof

end github_com.armon.go_chord

end Perennial
