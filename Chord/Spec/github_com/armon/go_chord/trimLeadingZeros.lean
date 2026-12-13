/- Lean-first (no Rocq counterpart).

`trimLeadingZeros`'s spec: a suffix of `b` (its bytes after the leading zeros; nothing is promised
of the value), owned.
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
abbrev trimLeadingZeros.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs }}
    (App (Val (@! github_com.armon.go_chord.trimLeadingZeros)) (Val #b))
  {{ (s : GoSlice), RET #s; ∃ bs' : List w8, s ↦* bs' }}

end spec

end github_com.armon.go_chord

end Perennial
