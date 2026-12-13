/- Lean-first (no Rocq counterpart).

`Ring.invokeDelegate`'s spec: the configuration's delegate is nil (`cfgOk`), so it returns (nil)
without calling `f`.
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
abbrev Ring.invokeDelegate.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r : Loc) (f : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingShared ok r }}
    (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!!
      go!"invokeDelegate")) (Val #f))
  {{ (c : Loc), RET #c; True }}

end spec

end github_com.armon.go_chord

end Perennial
