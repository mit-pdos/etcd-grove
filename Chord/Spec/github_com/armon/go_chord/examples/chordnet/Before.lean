/- Lean-first (no Rocq counterpart).

`chordnet.Before(h, a, b)` (`chordnet.go`): whether, going clockwise from `h` (`h` itself first), `a`
comes strictly before `b` (`ringBefore`); the three slices read only.
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.DeployDefs
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : NetProtoGS]

local notation "kpkg" => pkg_id.github_com.armon.go_chord.examples.chordnet

/-- See the file header. -/
abbrev Before.spec : Prop :=
  ∀ (h a b : GoSlice) (dh da db : DFrac) (H A B : List w8),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ h ↦*{dh} H ∗ a ↦*{da} A ∗ b ↦*{db} B }}
    (App (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.Before)) (Val #h)) (Val #a))
      (Val #b))
  {{ RET #(decide (ringBefore H A B)); h ↦*{dh} H ∗ a ↦*{da} A ∗ b ↦*{db} B }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
