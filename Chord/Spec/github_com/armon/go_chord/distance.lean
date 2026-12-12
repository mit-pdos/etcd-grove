/- Lean-first (no Rocq counterpart).

`distance`'s spec: a fresh slice of `w` bytes (the forward distance from `a` to `b` mod
`2^bits`; nothing is promised of its value); the two ids read.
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
abbrev distance.spec : Prop :=
  ∀ (a b : GoSlice) (A B : List w8) (da db : DFrac) (bits w : w64),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ a ↦*{da} A ∗ b ↦*{db} B ∗ ⌜0 ≤ sint.Z w⌝ }}
    (App (App (App (App (Val (@! github_com.armon.go_chord.distance)) (Val #a)) (Val #b)) (Val #bits))
      (Val #w))
  {{ (s : GoSlice), RET #s; a ↦*{da} A ∗ b ↦*{db} B ∗ ∃ bs : List w8, s ↦* bs }}

end spec

end github_com.armon.go_chord

end Perennial
