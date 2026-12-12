/- Lean-first (no Rocq counterpart).

`localVnode.schedule`'s spec: a vnode core arms its stabilization timer (`time.AfterFunc` with
`vn.stabilize`, under its lock).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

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
abbrev localVnode.schedule.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"schedule")) (Val #()))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
