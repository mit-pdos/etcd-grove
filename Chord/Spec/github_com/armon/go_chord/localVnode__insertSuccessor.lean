/- Lean-first (no Rocq counterpart).

`localVnode.insertSuccessor`'s spec: with `vn.mu` held, `s` put in its place in the successor list (an
ordered set, `succList`), unless it is nil, the vnode itself or listed; the list's length (8) and
its order kept.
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
abbrev localVnode.insertSuccessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv s : Loc) (succS : GoSlice) (succs : List Loc),
  succs.length = 8 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ lv.[localVnode, go!"successors"] ↦ succS ∗ succS ↦* succs ∗
      succList ok lv succs ∗ optVnodePtr ok s }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"insertSuccessor")) (Val #s))
  {{ RET #(); ∃ succs' : List Loc, lv.[localVnode, go!"successors"] ↦ succS ∗ succS ↦* succs' ∗
      succList ok lv succs' ∗ ⌜succs'.length = 8⌝ }}

end spec

end github_com.armon.go_chord

end Perennial
