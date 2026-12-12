/- Lean-first (no Rocq counterpart).

`TCPTransport.listen`'s spec (the accept loop, its own goroutine): over the transport, its listener
(open, at `a`, as `net.Listen` gave it) and `a`'s protocol; it never panics.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Net.Proof.net.Base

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
abbrev TCPTransport.listen.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t sock : Loc) (l : w64) (x : GoInterface) (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCP ok t ∗ t.[TCPTransport, go!"sock"] ↦□ sock ∗
      net.lisAt sock l x ∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
      netLisAt (extLocalGS netExt (L := hG.goose_localGS)) l a ∗
      chordAddr (Gg := hG.goose_globalGS) ok a }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"listen")) (Val #()))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
