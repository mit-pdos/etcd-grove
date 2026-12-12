/- Lean-first (no Rocq counterpart).

`closestPreceedingVnodeIterator.init`'s spec: the iterator's fields set (`cpOwn`): the cursors at the
slices' last entries, an empty `yielded` set.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs
public import Chord.Proof.github_com.armon.go_chord.FindSucDefs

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
abbrev closestPreceedingVnodeIterator.init.spec : Prop :=
  ∀ (cp : Loc) (v : github_com.armon.go_chord.closestPreceedingVnodeIterator) (lv : Loc)
    (succS fingS key : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ cp ↦ v ∗ ⌜0 ≤ sint.Z succS.len ∧ 0 ≤ sint.Z fingS.len⌝ }}
    (App (App (App (App (Val (cp @!! go.GoType.PointerType github_com.armon.go_chord.closestPreceedingVnodeIterator.ty @!!
      go!"init")) (Val #lv)) (Val #succS)) (Val #fingS)) (Val #key))
  {{ RET #(); cpOwn cp lv key succS fingS }}

end spec

end github_com.armon.go_chord

end Perennial
