/- Lean-first (no Rocq counterpart).

`chordnet.ms(max)` (`chordnet.go`): a duration (random, 0 to `max` milliseconds), for a `max` whose
successor is a positive `int`.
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
abbrev ms.spec : Prop :=
  ∀ (max : w64),
  uint.Z max < 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.armon.go_chord.examples.chordnet.ms)) (Val #max))
  {{ (x : time.Duration), RET #x; True }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
