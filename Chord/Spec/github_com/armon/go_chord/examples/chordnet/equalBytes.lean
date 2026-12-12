/- Lean-first (no Rocq counterpart).

`chordnet.equalBytes(a, b)` (`chordnet.go`): whether the two slices hold the same bytes, read only.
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
abbrev equalBytes.spec : Prop :=
  ∀ (a b : GoSlice) (xs ys : List w8) (dqa dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ a ↦*{dqa} xs ∗ b ↦*{dqb} ys }}
    (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.equalBytes)) (Val #a)) (Val #b))
  {{ RET #(decide (xs = ys)); a ↦*{dqa} xs ∗ b ↦*{dqb} ys }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
