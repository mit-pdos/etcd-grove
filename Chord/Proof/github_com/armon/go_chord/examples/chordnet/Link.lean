/- Lean-first (no Rocq counterpart).

`chordnet`'s linked result: `Node.spec`, from its proof over go-chord's linked results.
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.Node
public import Chord.Proof.github_com.armon.go_chord.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace EtcdGrove.chordnet

open github_com.armon.go_chord github_com.armon.go_chord.examples.chordnet

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

theorem wp_Node : Node.spec (GF := GF) (hG := hG) :=
  Node.wp_proof EtcdGrove.chord.wp_DefaultConfig EtcdGrove.chord.wp_InitTCPTransport
    EtcdGrove.chord.wp_Create EtcdGrove.chord.wp_Join EtcdGrove.chord.wp_Ring_Lookup
    EtcdGrove.chord.wp_Ring_Leave

end link

end EtcdGrove.chordnet

end Perennial
