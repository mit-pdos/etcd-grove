/- Lean-first (no Rocq counterpart).

`TCPTransport.Notify`'s spec (client): a `tcpNotifyReq` to `target`'s host; on success the reply's
vnodes, each nil or `ok` (`repFor`).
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
abbrev TCPTransport.Notify.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t target self : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ vnodePtr ok target ∗ vnodePtr ok self }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"Notify")) (Val #target)) (Val #self))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨
        ⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦* ps ∗ [∗list] p ∈ ps, optVnodePtr ok p) }}

end spec

end github_com.armon.go_chord

end Perennial
