/- Lean-first (no Rocq counterpart).

The proof of `decoder.getBool.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getBool

public import Chord.Spec.github_com.armon.go_chord.decoder__getInt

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

theorem decoder.getBool.wp_proof
    (wp_getInt : decoder.getInt.spec (GF := GF) (hG := hG)) :
    decoder.getBool.spec (GF := GF) (hG := hG) := by
  intro d bv rest
  wp_start as Hd
  wp_auto
  wp_apply wp_getInt d (if bv then W64 1 else W64 0) rest $$ [Hd] as Hd
  · iframe Hd
  cases bv
  · wp_auto
    iapply HΦ $$ Hd
  · wp_auto
    iapply HΦ $$ Hd


end proof

end github_com.armon.go_chord

end Perennial
