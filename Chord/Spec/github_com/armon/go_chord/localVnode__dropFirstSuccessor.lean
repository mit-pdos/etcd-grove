/- Lean-first (no Rocq counterpart).

`localVnode.dropFirstSuccessor`'s spec: under `vn.mu`, the successors shifted left past their first
entry if it is still `s` (non-nil); the lock invariant kept.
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
abbrev localVnode.dropFirstSuccessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv s : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ vnodePtr ok s }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"dropFirstSuccessor")) (Val #s))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
