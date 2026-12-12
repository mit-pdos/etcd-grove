/- Lean-first (no Rocq counterpart).

`TCPTransport.handleConn`'s spec: the acceptor's end of a connection `cn` on the chord wire
(its tokens fresh: `connEnd cn true (repProto ok) (reqProto ok) [] []`, what `accept_au` gives at a
`chordAddr`), served until a read, a decode or a write fails; every reply answers its request
(`repProto`).
-/
module

public import Chord.Proof.github_com.armon.go_chord.ErrMsg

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
abbrev TCPTransport.handleConn.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t conn : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t ∗ isTCPIn ok t ∗
      net.connAt (GF := GF) conn cn true a la ra ∗
      connEnd (Gg := hG.goose_globalGS) cn true (repProto (Gg := hG.goose_globalGS) ok) (reqProto ok)
        [] [] ∗ threadTok }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"handleConn")) (Val #conn))
  {{ RET #(); threadTok }}

end spec

end github_com.armon.go_chord

end Perennial
