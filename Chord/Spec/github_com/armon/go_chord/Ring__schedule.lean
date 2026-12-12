/- Lean-first (no Rocq counterpart).

`Ring.schedule`'s spec: a stabilization timer per vnode (no delegate: `cfgOk`).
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
abbrev Ring.schedule.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t : Loc) (vsl : GoSlice) (lvs : List Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ r.[Ring, go!"vnodes"] ↦□ vsl ∗
      vsl ↦*□ lvs ∗ [∗list] lv ∈ lvs, vnLocal ok r lv }}
    (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"schedule"))
      (Val #()))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
