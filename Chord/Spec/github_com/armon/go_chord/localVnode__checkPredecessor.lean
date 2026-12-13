/- Lean-first (no Rocq counterpart).

`localVnode.checkPredecessor`'s spec (a stabilization round's last step): the vnode core's lock
invariant kept; the error only logged (`errOk`: `log.Printf` formats it).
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
abbrev localVnode.checkPredecessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ threadTok }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"checkPredecessor")) (Val #()))
  {{ (err : GoInterface), RET #err; threadTok ∗ errOk err }}

end spec

end github_com.armon.go_chord

end Perennial
