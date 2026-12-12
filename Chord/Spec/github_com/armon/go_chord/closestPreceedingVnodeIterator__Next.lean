/- Lean-first (no Rocq counterpart).

`closestPreceedingVnodeIterator.Next`'s spec: an entry of the copies (nil or `ok`), or nil once
exhausted; the iterator kept (`cpOwn`), the copies and the key read.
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
abbrev closestPreceedingVnodeIterator.Next.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (cp lv : Loc) (key succS fingS : GoSlice) (kb : List w8)
    (succs fings : List Loc) (dk d1 d2 : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ cpOwn cp lv key succS fingS ∗
      key ↦*{dk} kb ∗ succS ↦*{d1} succs ∗ fingS ↦*{d2} fings ∗
      ([∗list] p ∈ succs, optVnodePtr ok p) ∗ ([∗list] p ∈ fings, optVnodePtr ok p) }}
    (App (Val (cp @!! go.GoType.PointerType github_com.armon.go_chord.closestPreceedingVnodeIterator.ty @!!
      go!"Next")) (Val #()))
  {{ (p : Loc), RET #p; cpOwn cp lv key succS fingS ∗ key ↦*{dk} kb ∗ succS ↦*{d1} succs ∗
      fingS ↦*{d2} fings ∗ optVnodePtr ok p }}

end spec

end github_com.armon.go_chord

end Perennial
