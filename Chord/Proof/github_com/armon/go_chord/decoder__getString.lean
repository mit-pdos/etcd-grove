/- Lean-first (no Rocq counterpart).

The proof of `decoder.getString.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getString

public import Chord.Spec.github_com.armon.go_chord.decoder__getBytes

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

theorem decoder.getString.wp_proof
    (wp_getBytes : decoder.getBytes.spec (GF := GF) (hG := hG)) :
    decoder.getString.spec (GF := GF) (hG := hG) := by
  intro d s rest hs
  wp_start as Hd
  wp_auto
  wp_apply wp_getBytes d s rest hs $$ [Hd] as %sl ⟨Hd, Hsl⟩
  · iframe Hd
  wp_apply (wp_bytes_to_string sl s (DFrac.own 1)) $$ Hsl
  iintro -
  wp_auto
  iapply HΦ $$ Hd


end proof

end github_com.armon.go_chord

end Perennial
