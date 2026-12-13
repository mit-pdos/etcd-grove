/- Lean-first (no Rocq counterpart).

`closest_preceeding_vnode`'s spec: one of the two vnodes (which one is the ring arithmetic's; nothing
is promised of it: safety never rests on it); the key read.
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
abbrev closest_preceeding_vnode.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (a b : Loc) (key : GoSlice) (kb : List w8) (dk : DFrac) (bits : w64),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ vnodePtr ok a ∗ vnodePtr ok b ∗ key ↦*{dk} kb }}
    (App (App (App (App (Val (@! github_com.armon.go_chord.closest_preceeding_vnode)) (Val #a)) (Val #b))
      (Val #key)) (Val #bits))
  {{ (p : Loc), RET #p; ⌜p = a ∨ p = b⌝ ∗ key ↦*{dk} kb }}

end spec

end github_com.armon.go_chord

end Perennial
