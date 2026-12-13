/- Lean-first (no Rocq counterpart).

`d.getString()` on a length-prefixed string `s`: `s`.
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
abbrev decoder.getString.spec : Prop :=
  ∀ (d : Loc) (s : GoString) (rest : List w8), s.length < 2 ^ 64 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ decAt d (lp s ++ rest) }}
    (App (Val (d @!! go.GoType.PointerType github_com.armon.go_chord.decoder.ty @!!
      go!"getString")) (Val #()))
  {{ RET #s; decAt d rest }}

end spec

end github_com.armon.go_chord

end Perennial
