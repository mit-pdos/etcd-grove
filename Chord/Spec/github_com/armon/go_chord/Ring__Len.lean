/- Lean-first (no Rocq counterpart).

`Ring.Len`'s spec (`sort.Interface`): the number of the ring's vnodes.
-/
module

public import Chord.Proof.github_com.armon.go_chord.RingInitDefs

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
abbrev Ring.Len.spec : Prop :=
  ∀ (r : Loc) (vsl : GoSlice) (l : List (Loc × List w8)),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ ringSortOwn r vsl l }}
    (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"Len"))
      (Val #()))
  {{ RET #(W64 l.length); ringSortOwn r vsl l }}

end spec

end github_com.armon.go_chord

end Perennial
