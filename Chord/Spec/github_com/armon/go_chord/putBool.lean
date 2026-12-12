/- Lean-first (no Rocq counterpart).

`putBool`'s spec: the word 1 or 0 appended.
-/
module

public import Chord.Proof.github_com.armon.go_chord.ErrMsg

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
abbrev putBool.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (x : Bool), (bs.length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (@! github_com.armon.go_chord.putBool)) (Val #b)) (Val #x))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ u64Le (if x then W64 1 else W64 0)) ∗
      ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end github_com.armon.go_chord

end Perennial
