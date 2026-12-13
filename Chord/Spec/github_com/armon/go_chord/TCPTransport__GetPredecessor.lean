/- Lean-first (no Rocq counterpart).

`TCPTransport.GetPredecessor`'s spec (client): a `tcpGetPredReq` to `vn`'s host; the reply's vnode,
nil or `ok` (`repFor`; nil on an error).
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
abbrev TCPTransport.GetPredecessor.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ vnodePtr ok vn }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"GetPredecessor")) (Val #vn))
  {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); errOk err ∗ optVnodePtr ok p }}

end spec

end github_com.armon.go_chord

end Perennial
