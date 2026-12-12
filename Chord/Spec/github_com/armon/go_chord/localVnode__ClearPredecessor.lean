/- Lean-first (no Rocq counterpart).

`localVnode.ClearPredecessor`'s spec (RPC): the predecessor cleared if it is `p` (by its
string); no error (the delegate is nil: `cfgOk`).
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
abbrev localVnode.ClearPredecessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv p : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ optVnodePtr ok p }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"ClearPredecessor")) (Val #p))
  {{ RET #interface.nil; True }}

end spec

end github_com.armon.go_chord

end Perennial
