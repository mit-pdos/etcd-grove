/- Lean-first (no Rocq counterpart).

`t.returnConn(o)`: the pooled connection `o` back into the pool (or closed, once shut down).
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
abbrev TCPTransport.returnConn.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t : Loc) (host : GoString) (o : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ pooledConn ok host o }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"returnConn")) (Val #o))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
