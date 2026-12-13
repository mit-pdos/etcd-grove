/- Lean-first (no Rocq counterpart).

`putString(b, s)`: `b` with the string `s` appended, length-prefixed (`lp`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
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
abbrev putString.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (s : GoString), (bs.length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (@! github_com.armon.go_chord.putString)) (Val #b)) (Val #s))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ lp s) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end github_com.armon.go_chord

end Perennial
