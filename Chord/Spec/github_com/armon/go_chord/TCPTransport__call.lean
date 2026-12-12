/- Lean-first (no Rocq counterpart).

`t.call(host, req)`: sends the request body `req` (the encoding of `rq`, naming only `ok` vnodes and
fitting a frame) to `host` and returns a reply to it (`repFor`), or an error (a timeout among them: the
exchange's goroutine then goes on alone, with the connection).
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
abbrev TCPTransport.call.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t : Loc) (host : GoString) (req : GoSlice) (rq : Req),
  reqOk ok rq → (encReq rq).length ≤ frameMax →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ chordAddr (Gg := hG.goose_globalGS) ok host ∗
      req ↦*□ encReq rq }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"call")) (Val #host)) (Val #req))
  {{ (resp : GoSlice) (err : GoInterface), RET (PairV #resp #err); errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ ∃ r : Rep, resp ↦* encRep r ∗
        ⌜repFor ok rq r ∧ (encRep r).length ≤ frameMax⌝)) }}

end spec

end github_com.armon.go_chord

end Perennial
