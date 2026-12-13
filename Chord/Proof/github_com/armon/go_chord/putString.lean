/- Lean-first (no Rocq counterpart).

The proof of `putString.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.putString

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

theorem putString.wp_proof
    (wp_WriteLenPrefixedBytes : github_com.tchajed.marshal.WriteLenPrefixedBytes.spec (GF := GF) (hG := hG)) :
    putString.spec (GF := GF) (hG := hG) := by
  intro b bs s hb
  wp_start as ⟨Hb, Hc⟩
  wp_auto
  wp_apply (wp_string_to_bytes s) as %sl ⟨Hsl, -⟩
  wp_apply wp_WriteLenPrefixedBytes b bs sl (DFrac.own 1) s hb $$ [Hb Hc Hsl] as %b' ⟨Hb, Hc, -⟩
  · iframe Hb Hc Hsl
  iapply HΦ
  iframe Hc
  unfold lp; rw [List.append_assoc]; iexact Hb


end proof

end github_com.armon.go_chord

end Perennial
