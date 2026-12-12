/- Lean-first (no Rocq counterpart).

The proof of `Ring.invokeDelegate.spec`: the configuration's delegate is nil (`cfgOk`), so it
returns at once.
-/
module

public import Chord.Spec.github_com.armon.go_chord.Ring__invokeDelegate
import all Chord.Proof.github_com.armon.go_chord.Api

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

theorem Ring.invokeDelegate.wp_proof : Ring.invokeDelegate.spec (GF := GF) (hG := hG) := by
  intro ok r f
  wp_start as #Hsh
  unfold isRingShared isRingSharedAt
  icases Hsh with ⟨%lt, %t, %cfg, %cv, #Hcfg, #Hcv, %Hcok, -, -, -⟩
  obtain ⟨⟨-, -, -, Hdel⟩, -⟩ := Hcok
  iStructNamed Hcv
  wp_auto
  rw [Hdel]
  wp_auto
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
