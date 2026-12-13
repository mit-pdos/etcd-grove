/- Lean-first (no Rocq counterpart).

`TCPTransport.Register`'s spec: a vnode core registered in the TCP transport's dispatch map.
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
abbrev TCPTransport.Register.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPIn ok t ∗ isVnodeCore ok lv }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"Register")) (Val #(lv.[localVnode, go!"Vnode"]))) (Val #(vnodeRPCVal lv)))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
