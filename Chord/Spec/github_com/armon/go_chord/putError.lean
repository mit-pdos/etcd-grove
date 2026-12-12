/- Lean-first (no Rocq counterpart).

`putError`'s spec: the error encoded (`encErr`: nil, or `Error()`'s message, `errMsg`).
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
abbrev putError.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (err : GoInterface), (bs.length : Int) + 16 ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ errMsg err }}
    (App (App (Val (@! github_com.armon.go_chord.putError)) (Val #b)) (Val #err))
  {{ (b' : GoSlice), RET #b'; ∃ e : Option GoString, b' ↦* (bs ++ encErr e) ∗
      ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜err = interface.nil → e = none⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
