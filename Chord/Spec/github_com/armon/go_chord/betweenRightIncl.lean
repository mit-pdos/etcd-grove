/- Lean-first (no Rocq counterpart).

`betweenRightIncl`'s spec: whether `key` is between `id1` and `id2` on the ring, right inclusive
(`ringBetweenRI`: a lookup's answer is in order from the key because of it); the three byte slices kept.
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
abbrev betweenRightIncl.spec : Prop :=
  ∀ (a b k : GoSlice) (da db dk : DFrac) (A B K : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ a ↦*{da} A ∗ b ↦*{db} B ∗ k ↦*{dk} K }}
    (App (App (App (Val (@! github_com.armon.go_chord.betweenRightIncl)) (Val #a)) (Val #b)) (Val #k))
  {{ RET #(decide (ringBetweenRI A B K)); a ↦*{da} A ∗ b ↦*{db} B ∗ k ↦*{dk} K }}

end spec

end github_com.armon.go_chord

end Perennial
