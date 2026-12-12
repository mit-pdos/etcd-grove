/- Lean-first (no Rocq counterpart).

`putVnodes`'s spec: the list's length, then each vnode (`encVnodes`).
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
abbrev putVnodes.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (vns : GoSlice) (ps : List Loc) (vs : List (Option VnodeV))
    (dq : DFrac),
  ((bs ++ encVnodes vs).length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ vns ↦*{dq} ps ∗
      [∗list] p; o ∈ ps; vs, vnodeIs o p }}
    (App (App (Val (@! github_com.armon.go_chord.putVnodes)) (Val #b)) (Val #vns))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ encVnodes vs) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      vns ↦*{dq} ps }}

end spec

end github_com.armon.go_chord

end Perennial
