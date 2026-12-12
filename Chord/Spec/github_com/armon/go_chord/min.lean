/- Lean-first (no Rocq counterpart).

`min`'s spec (the package's own `min(a, b int) int`, not Go's builtin): the smaller of the two.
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
abbrev min.spec : Prop :=
  ∀ (a b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg }}
    (App (App (Val (@! github_com.armon.go_chord.min)) (Val #a)) (Val #b))
  {{ RET #(if sint.Z a ≤ sint.Z b then a else b); True }}

end spec

end github_com.armon.go_chord

end Perennial
