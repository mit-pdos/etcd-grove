/- Lean-first (no Rocq counterpart).

`t.setupConn(c)`: two socket options on the connection `c` (`SetNoDelay`, `SetKeepAlive`), their
errors ignored; nothing changes that a spec names.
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
abbrev TCPTransport.setupConn.spec : Prop :=
  ∀ (t c : Loc) (cn : Nat) (s : Bool) (a : GoString) (la ra : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ net.connAt (GF := GF) c cn s a la ra ∗
      connIs (Gg := hG.goose_globalGS) cn }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"setupConn")) (Val #c))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
