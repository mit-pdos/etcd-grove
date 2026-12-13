/- Lean-first (no Rocq counterpart).

`t.getConn(host)`: a pooled connection to `host` at a request boundary (`pooledConn`), from the pool
or freshly dialed, or an error.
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
abbrev TCPTransport.getConn.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t : Loc) (host : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ chordAddr (Gg := hG.goose_globalGS) ok host }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"getConn")) (Val #host))
  {{ (o : Loc) (err : GoInterface), RET (PairV #o #err); errOk err ∗
      (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ pooledConn ok host o)) }}

end spec

end github_com.armon.go_chord

end Perennial
