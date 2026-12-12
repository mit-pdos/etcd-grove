/- Lean-first (no Rocq counterpart).

`d.done()`: whether the decoder read its body to the end.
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
abbrev decoder.done.spec : Prop :=
  ∀ (d : Loc) (bs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ decAt d bs }}
    (App (Val (d @!! go.GoType.PointerType github_com.armon.go_chord.decoder.ty @!!
      go!"done")) (Val #()))
  {{ RET #(decide (bs = [])); decAt d bs }}

end spec

end github_com.armon.go_chord

end Perennial
