/- Lean-first (no Rocq counterpart).

`Ring.nearestVnode`'s spec: one of the ring's vnodes.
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
abbrev Ring.nearestVnode.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r : Loc) (vsl : GoSlice) (lvs : List Loc) (key : GoSlice) (kb : List w8)
    (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ r.[Ring, go!"vnodes"] ↦□ vsl ∗ vsl ↦*□ lvs ∗
      ⌜lvs.length = 8⌝ ∗ ([∗list] lv ∈ lvs, vnLocal ok r lv) ∗ key ↦*{dq} kb }}
    (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"nearestVnode"))
      (Val #key))
  {{ (lv : Loc), RET #lv; ⌜lv ∈ lvs⌝ ∗ key ↦*{dq} kb }}

end spec

end github_com.armon.go_chord

end Perennial
