/- Lean-first (no Rocq counterpart).

`LocalTransport.Ping`'s spec: a local vnode answers alive; another is pinged over TCP.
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
abbrev LocalTransport.Ping.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isLocalTr ok r lt t ∗ vnodePtr ok vn ∗ threadTok }}
    (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"Ping")) (Val #vn))
  {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); threadTok ∗ errOk err }}

end spec

end github_com.armon.go_chord

end Perennial
