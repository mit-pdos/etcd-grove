/- Lean-first (no Rocq counterpart).

`LocalTransport.Register`'s spec: a local vnode of the ring `r` registered in the ring's
`LocalTransport` and, as a vnode core, in the TCP transport under it.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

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
abbrev LocalTransport.Register.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ isTCPIn ok t ∗ vnLocal ok r lv }}
    (App (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"Register")) (Val #(lv.[localVnode, go!"Vnode"]))) (Val #(vnodeRPCVal lv)))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
