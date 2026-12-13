/- Lean-first (no Rocq counterpart).

`LocalTransport.GetPredecessor`'s spec: the predecessor of `vn` (local, or over TCP), nil or `ok`.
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
abbrev LocalTransport.GetPredecessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ vnodePtr ok vn ∗ threadTok }}
    (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"GetPredecessor")) (Val #vn))
  {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); threadTok ∗ errOk err ∗ optVnodePtr ok p }}

end spec

end github_com.armon.go_chord

end Perennial
