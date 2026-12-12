/- Lean-first (no Rocq counterpart).

The proof of `DefaultConfig.spec` (`Chord/Spec/github_com/armon/go_chord/DefaultConfig.lean`): the
composite literal, read off.
-/
module

public import Chord.Spec.github_com.armon.go_chord.DefaultConfig

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem DefaultConfig.wp_proof : DefaultConfig.spec (GF := GF) (hG := hG) := fun host => by
  wp_start
  wp_auto
  iapply HΦ
  iexists _
  iframe
  ipureintro
  refine ⟨rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

end proof

end github_com.armon.go_chord

end Perennial
