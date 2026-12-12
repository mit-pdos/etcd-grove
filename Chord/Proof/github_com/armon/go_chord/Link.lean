/- Lean-first (no Rocq counterpart).

go-chord's linked results: each cross-package spec (`Chord/Spec/github_com/armon/go_chord/`) from its
proof, with its callees' specs linked in as the proofs are written (phase 3,
`notes/chord-plain-plan.md` §6).
-/
module

public import Chord.Proof.github_com.armon.go_chord.DefaultConfig
public import Chord.Proof.github_com.armon.go_chord.InitTCPTransport
public import Chord.Proof.github_com.armon.go_chord.Create
public import Chord.Proof.github_com.armon.go_chord.Join
public import Chord.Proof.github_com.armon.go_chord.Ring__Lookup
public import Chord.Proof.github_com.armon.go_chord.Ring__Leave

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace EtcdGrove.chord

open github_com.armon.go_chord

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : Net.NetProtoGS]

theorem wp_DefaultConfig : DefaultConfig.spec (GF := GF) (hG := hG) := DefaultConfig.wp_proof
theorem wp_InitTCPTransport : InitTCPTransport.spec (GF := GF) (hG := hG) :=
  InitTCPTransport.wp_proof
theorem wp_Create : Create.spec (GF := GF) (hG := hG) := Create.wp_proof
theorem wp_Join : Join.spec (GF := GF) (hG := hG) := Join.wp_proof
theorem wp_Ring_Lookup : Ring.Lookup.spec (GF := GF) (hG := hG) := Ring.Lookup.wp_proof
theorem wp_Ring_Leave : Ring.Leave.spec (GF := GF) (hG := hG) := Ring.Leave.wp_proof

end link

end EtcdGrove.chord

end Perennial
