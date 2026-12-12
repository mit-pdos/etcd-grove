/- Lean-first (no Rocq counterpart).

The proof of `chordnet.Config.spec`: `DefaultConfig`, then the two stores of the stabilization interval.
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.Config
public import Chord.Spec.github_com.armon.go_chord.DefaultConfig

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

theorem Config.wp_proof
    (wp_DefaultConfig : DefaultConfig.spec (GF := GF) (hG := hG)) :
    Config.spec (GF := GF) (hG := hG) := by
  intro v d i a ha
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold chord_dist.deployRepr at Hd'
  ihave %Hls := ownSlice_len _ _ _ $$ Hd'
  have hi : uint.nat i < d.nodes.length := by
    obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 ha
    exact h
  wp_auto
  have h0 : 0 ≤ sint.Z i := by word
  have hc : sint.Z i < sint.Z v.Nodes'.len := by word
  simp only [h0, hc, _root_.and_self, ↓reduceIte]
  have hsk : (sint.Z i).toNat = uint.nat i := by word
  wp_apply (wp_load_slice_index v.Nodes' (sint.Z i) d.nodes DFrac.discard a h0) $$ [] as -
  · iframe #; ipureintro; rw [hsk]; exact ha
  wp_apply wp_DefaultConfig a as %c ⟨%cv, Hc, %Hcv⟩
  iapply HΦ
  iexists _
  iframe
  ipureintro
  exact Hcv

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
