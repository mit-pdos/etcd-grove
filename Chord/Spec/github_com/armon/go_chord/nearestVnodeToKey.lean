/- Lean-first (no Rocq counterpart).

`nearestVnodeToKey`'s spec: one of the (non-empty) list's vnodes.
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
abbrev nearestVnodeToKey.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (sl : GoSlice) (ps : List Loc) (dq : DFrac) (key : GoSlice) (kb : List w8)
    (dk : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ sl ↦*{dq} ps ∗ ⌜ps ≠ []⌝ ∗ ([∗list] p ∈ ps, vnodePtr ok p) ∗
      key ↦*{dk} kb }}
    (App (App (Val (@! github_com.armon.go_chord.nearestVnodeToKey)) (Val #sl)) (Val #key))
  {{ (p : Loc), RET #p; ⌜p ∈ ps⌝ ∗ sl ↦*{dq} ps ∗ key ↦*{dk} kb }}

end spec

end github_com.armon.go_chord

end Perennial
