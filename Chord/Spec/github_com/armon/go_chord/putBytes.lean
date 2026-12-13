/- Lean-first (no Rocq counterpart).

`putBytes(b, s)`: `b` with `s` appended, length-prefixed (`lp`).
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
abbrev putBytes.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (s : GoSlice) (sb : List w8) (dq : DFrac),
  (bs.length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ s ↦*{dq} sb }}
    (App (App (Val (@! github_com.armon.go_chord.putBytes)) (Val #b)) (Val #s))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ lp sb) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      s ↦*{dq} sb }}

end spec

end github_com.armon.go_chord

end Perennial
