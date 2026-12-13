/- Lean-first (no Rocq counterpart).

`distanceWidth`'s spec: a width at least each slice's length (and non-negative).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs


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
abbrev distanceWidth.spec : Prop :=
  ∀ (a b : GoSlice) (bits : w64),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ ⌜0 ≤ sint.Z a.len ∧ 0 ≤ sint.Z b.len⌝ }}
    (App (App (App (Val (@! github_com.armon.go_chord.distanceWidth)) (Val #a)) (Val #b)) (Val #bits))
  {{ (w : w64), RET #w; ⌜sint.Z a.len ≤ sint.Z w ∧ sint.Z b.len ≤ sint.Z w⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
