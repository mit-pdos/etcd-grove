/- Lean-first (no Rocq counterpart).

The proof of `Ring.stopDelegate.spec`: the ring's configuration has no delegate (`cfgOk`), so it
returns at once.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__stopDelegate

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

theorem Ring.stopDelegate.wp_proof : Ring.stopDelegate.spec (GF := GF) (hG := hG) := by
  intro ok r lt t
  wp_start as #Hsh
  unfold isRingSharedAt
  icases Hsh with ⟨%cfg, %cv, #Hcfg, #Hcv, %Hcok, -⟩
  iStructNamed Hcv
  obtain ⟨⟨-, -, -, Hdel⟩, -⟩ := Hcok
  wp_auto
  rw [Hdel]
  wp_auto
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
