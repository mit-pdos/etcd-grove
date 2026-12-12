/- Lean-first (no Rocq counterpart).

`d.getVnodes()` on an encoded list of vnodes `vs` (`encVnodes`): a slice of pointers that are them.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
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
abbrev decoder.getVnodes.spec : Prop :=
  ∀ (d : Loc) (vs : List (Option VnodeV)) (rest : List w8), (encVnodes vs ++ rest).length < 2 ^ 64 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ decAt d (encVnodes vs ++ rest) }}
    (App (Val (d @!! go.GoType.PointerType github_com.armon.go_chord.decoder.ty @!!
      go!"getVnodes")) (Val #()))
  {{ (sl : GoSlice), RET #sl; decAt d rest ∗ ∃ ps : List Loc, sl ↦* ps ∗
      [∗list] p; o ∈ ps; vs, vnodeIs o p }}

end spec

end github_com.armon.go_chord

end Perennial
