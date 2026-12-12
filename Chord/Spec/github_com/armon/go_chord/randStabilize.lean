/- Lean-first (no Rocq counterpart).

`randStabilize(conf)`'s spec: a duration (`rand.Float64` scaled between the configuration's bounds;
nothing is promised of it).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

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
abbrev randStabilize.spec : Prop :=
  ∀ (cfg : Loc) (cv : github_com.armon.go_chord.Config),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ cfg ↦□ cv }}
    (App (Val (@! github_com.armon.go_chord.randStabilize)) (Val #cfg))
  {{ (d : time.Duration), RET #d; True }}

end spec

end github_com.armon.go_chord

end Perennial
