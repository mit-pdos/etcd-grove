/- Lean-first (no Rocq counterpart).

`chord.DefaultConfig(hostname)` (`chord.go`): a new configuration, go-chord's default, at the host
`hostname` (phase 2 interface, `notes/chord-plain-plan.md` §7). The caller owns it, and may change
its stabilization interval (`chordnet.Config` does) before handing it to `Create` or `Join`.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev DefaultConfig.spec : Prop :=
  ∀ (host : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg }}
    (App (Val (@! github_com.armon.go_chord.DefaultConfig)) (Val #host))
  {{ (c : Loc), RET #c; ∃ cv : github_com.armon.go_chord.Config,
      c ↦ cv ∗ ⌜cv.Hostname' = host ∧ cfgOk cv⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
