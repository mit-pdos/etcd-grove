/- Lean-first (no Rocq counterpart).

`chordnet.VnodeId(host, idx)` (`chordnet.go`): go-chord's id of `host`'s vnode `idx` (`chordId`), in a new
slice the caller owns. SHA-1 must not panic: the `fips140` GODEBUG setting is unset or `off`.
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
abbrev VnodeId.spec : Prop :=
  ∀ (host : GoString) (idx : w64),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) kpkg }}
    (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.VnodeId)) (Val #host)) (Val #idx))
  {{ (s : GoSlice), RET #s; s ↦* chordId host (uint.nat idx) }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
