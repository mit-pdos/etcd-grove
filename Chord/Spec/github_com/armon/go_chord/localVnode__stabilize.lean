/- Lean-first (no Rocq counterpart).

`localVnode.stabilize`'s spec: one stabilization round of a vnode core (it reschedules itself
unless the ring is shut down). The timer's goroutine's `threadTok` pays for the transport's read
locks (H1).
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
abbrev localVnode.stabilize.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ threadTok }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"stabilize")) (Val #()))
  {{ RET #(); threadTok }}

end spec

end github_com.armon.go_chord

end Perennial
