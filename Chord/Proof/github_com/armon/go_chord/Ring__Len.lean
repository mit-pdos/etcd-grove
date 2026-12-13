/- Lean-first (no Rocq counterpart).

The proof of `Ring.Len.spec`.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__Len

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

theorem Ring.Len.wp_proof : Ring.Len.spec (GF := GF) (hG := hG) := by
  intro r vsl l
  wp_start as Hown
  iunfold ringSortOwn at Hown
  icases Hown with ⟨Hv, Hsl, #Hids⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_auto
  have : vsl.len = W64 l.length := by
    simp only [List.length_map] at Hlen
    have := Hlen.1; have := Hlen.2; word
  rw [this]
  iapply HΦ
  iunfold ringSortOwn
  iframe Hv Hsl Hids

end proof

end github_com.armon.go_chord

end Perennial
