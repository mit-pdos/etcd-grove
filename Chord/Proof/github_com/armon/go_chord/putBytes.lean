/- Lean-first (no Rocq counterpart).

The proof of `putBytes.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putBytes

public import Perennial.Spec.github_com.tchajed.marshal.WriteLenPrefixedBytes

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

theorem putBytes.wp_proof
    (wp_WriteLenPrefixedBytes : github_com.tchajed.marshal.WriteLenPrefixedBytes.spec (GF := GF) (hG := hG)) :
    putBytes.spec (GF := GF) (hG := hG) := by
  intro b bs s sb dq hb
  wp_start as ⟨Hb, Hc, Hs⟩
  wp_auto
  wp_apply wp_WriteLenPrefixedBytes b bs s dq sb hb $$ [Hb Hc Hs] as %b' ⟨Hb, Hc, Hs⟩
  · iframe Hb Hc Hs
  iapply HΦ
  iframe Hc Hs
  unfold lp; rw [List.append_assoc]; iexact Hb


end proof

end github_com.armon.go_chord

end Perennial
