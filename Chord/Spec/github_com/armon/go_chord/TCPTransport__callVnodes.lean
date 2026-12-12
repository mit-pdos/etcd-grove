/- Lean-first (no Rocq counterpart).

`t.callVnodes(host, req)`: `call` for a request whose reply is a list of vnodes: the list decoded
(pointers that are the reply's vnodes, `vnodeIs`), or an error.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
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
abbrev TCPTransport.callVnodes.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t : Loc) (host : GoString) (req : GoSlice) (rq : Req),
  reqOk ok rq → (encReq rq).length ≤ frameMax →
  (∀ r, repFor ok rq r → ∃ vs e, r = .vnodes vs e) →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ chordAddr (Gg := hG.goose_globalGS) ok host ∗
      req ↦*□ encReq rq }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"callVnodes")) (Val #host)) (Val #req))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ ∃ (ps : List Loc) (vs : List (Option VnodeV)),
        sl ↦* ps ∗ ⌜repFor ok rq (.vnodes vs none)⌝ ∗ [∗list] p; o ∈ ps; vs, vnodeIs o p)) }}

end spec

end github_com.armon.go_chord

end Perennial
