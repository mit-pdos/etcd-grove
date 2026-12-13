/- Lean-first (no Rocq counterpart).

`chordnet.Config(d, i)` (`chordnet.go`): a new configuration, owned by the caller, go-chord's default
but for its stabilization interval (`cfgOk`), at the host `d.Nodes[i]`.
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
abbrev Config.spec : Prop :=
  ∀ (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : chord_dist.Deployment)
    (i : w64) (a : GoString),
  d.nodes[uint.nat i]? = some a →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d }}
    (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.Config)) (Val #v)) (Val #i))
  {{ (c : Loc), RET #c; ∃ cv : github_com.armon.go_chord.Config,
      c ↦ cv ∗ ⌜cv.Hostname' = a ∧ cfgOk cv⌝ }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
