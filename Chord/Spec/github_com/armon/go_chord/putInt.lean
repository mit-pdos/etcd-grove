/- Lean-first (no Rocq counterpart).

`putInt(b, x)`: `b` with `x`'s 8-byte little-endian word appended (`marshal.WriteInt`).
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
abbrev putInt.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (x : w64), (bs.length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (@! github_com.armon.go_chord.putInt)) (Val #b)) (Val #x))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ u64Le x) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end github_com.armon.go_chord

end Perennial
