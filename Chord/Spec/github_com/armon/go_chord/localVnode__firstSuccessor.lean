/- Lean-first (no Rocq counterpart).

`localVnode.firstSuccessor`'s spec: the first successor, read under `vn.mu`: nil or `ok`.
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
abbrev localVnode.firstSuccessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv r : Loc) (γ : GName),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ vnLocalG ok r lv γ }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"firstSuccessor")) (Val #()))
  {{ (p : Loc), RET #p; optVnodePtr ok p ∗ (⌜p = null⌝ ∨ dghostVar γ DFrac.discard true) }}

end spec

end github_com.armon.go_chord

end Perennial
