/- Lean-first (no Rocq counterpart).

`putVnode(b, vn)`: `b` with the vnode `vn` is (`vnodeIs`) appended (`encVnode`).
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
abbrev putVnode.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (o : Option VnodeV) (p : Loc),
  ((bs ++ encVnode o).length : Int) + 8 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ vnodeIs o p }}
    (App (App (Val (@! github_com.armon.go_chord.putVnode)) (Val #b)) (Val #p))
  {{ (b' : GoSlice), RET #b'; b' ↦* (bs ++ encVnode o) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end github_com.armon.go_chord

end Perennial
