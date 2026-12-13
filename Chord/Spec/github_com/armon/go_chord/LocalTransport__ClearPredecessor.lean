/- Lean-first (no Rocq counterpart).

`LocalTransport.ClearPredecessor`'s spec: `target` (local, or over TCP) told to clear `self` as its
predecessor.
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
abbrev LocalTransport.ClearPredecessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t target self : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ vnodePtr ok target ∗
      vnodePtr ok self ∗ threadTok }}
    (App (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"ClearPredecessor")) (Val #target)) (Val #self))
  {{ (err : GoInterface), RET #err; threadTok ∗ errOk err }}

end spec

end github_com.armon.go_chord

end Perennial
