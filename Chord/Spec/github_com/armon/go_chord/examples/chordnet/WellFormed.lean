/- Lean-first (no Rocq counterpart).

`chordnet.WellFormed(d)` (`chordnet.go`): whether the deployment the Go value holds is well formed
(`chord_dist.Deployment.WF`), exactly.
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
abbrev WellFormed.spec : Prop :=
  ∀ (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : chord_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d }}
    (App (Val (@! github_com.armon.go_chord.examples.chordnet.WellFormed)) (Val #v))
  {{ RET #(open Classical in decide d.WF); True }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
