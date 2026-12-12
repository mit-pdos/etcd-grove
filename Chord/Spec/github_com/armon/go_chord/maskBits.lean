/- Lean-first (no Rocq counterpart).

`maskBits`'s spec: the bytes of `b` changed in place (the bits at `bits` and above cleared;
nothing is promised of the value), its length kept.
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
abbrev maskBits.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (bits : w64),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs }}
    (App (App (Val (@! github_com.armon.go_chord.maskBits)) (Val #b)) (Val #bits))
  {{ RET #(); ∃ bs' : List w8, b ↦* bs' ∗ ⌜bs'.length = bs.length⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
