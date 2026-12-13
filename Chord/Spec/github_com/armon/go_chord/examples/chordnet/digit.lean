/- Lean-first (no Rocq counterpart).

`chordnet.digit(n)` (`chordnet.go`): a string (`n`'s last decimal digit).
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
abbrev digit.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (Val (@! github_com.armon.go_chord.examples.chordnet.digit)) (Val #n))
  {{ (s : GoString), RET #s; True }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
