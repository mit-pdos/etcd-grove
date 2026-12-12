/- Lean-first (no Rocq counterpart).

`d.getVnode()` on an encoded vnode `o` (`encVnode`): a pointer that is it (`vnodeIs`).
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
abbrev decoder.getVnode.spec : Prop :=
  ∀ (d : Loc) (o : Option VnodeV) (rest : List w8), (encVnode o).length < 2 ^ 64 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ decAt d (encVnode o ++ rest) }}
    (App (Val (d @!! go.GoType.PointerType github_com.armon.go_chord.decoder.ty @!!
      go!"getVnode")) (Val #()))
  {{ (p : Loc), RET #p; decAt d rest ∗ vnodeIs o p }}

end spec

end github_com.armon.go_chord

end Perennial
