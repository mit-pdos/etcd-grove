/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/state/Link.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`state`'s linked results (the functions SwiftPaxos's replicas call).
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.Hyps
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.state.KeyComparator
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.state.NIL
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.state.InitState
public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.state.Command__Execute
public import Proof.github_com.emirpasic.gods.maps.treemap.Results

@[expose] public section

noncomputable section

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasClock

section link
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions]
variable [sync.Assumptions] [SwiftNetPkgState GF] [SwiftHyps GF] [SwiftBufioDeps GF] [SwCounts]

/-- The lab's names of gods' treemap's specs over the kit's `isTreeMap` (gods' own
representation): proved (`treemap.hyps_true`, notes/gods-verified.md). -/
theorem _root_.Perennial.github_com.emirpasic.gods.maps.treemap.wp_NewWith :
    github_com.emirpasic.gods.maps.treemap.NewWith.spec (GF := GF) isTreeMap :=
  github_com.emirpasic.gods.maps.treemap.hyps_true.NewWith_spec
theorem _root_.Perennial.github_com.emirpasic.gods.maps.treemap.Map.wp_Put :
    github_com.emirpasic.gods.maps.treemap.Map.Put.spec (GF := GF) isTreeMap :=
  github_com.emirpasic.gods.maps.treemap.hyps_true.Put_spec
theorem _root_.Perennial.github_com.emirpasic.gods.maps.treemap.Map.wp_Get :
    github_com.emirpasic.gods.maps.treemap.Map.Get.spec (GF := GF) isTreeMap :=
  github_com.emirpasic.gods.maps.treemap.hyps_true.Get_spec

theorem state.wp_KeyComparator : state.KeyComparator.spec (GF := GF) :=
  state.KeyComparator.wp_proof
theorem state.wp_NIL : state.NIL.spec (GF := GF) := state.NIL.wp_proof
theorem state.wp_InitState : state.InitState.spec (GF := GF) :=
  state.InitState.wp_proof state.wp_KeyComparator github_com.emirpasic.gods.maps.treemap.wp_NewWith
theorem state.Command.wp_Execute : state.Command.Execute.spec (GF := GF) :=
  state.Command.Execute.wp_proof state.wp_NIL github_com.emirpasic.gods.maps.treemap.Map.wp_Put
    github_com.emirpasic.gods.maps.treemap.Map.wp_Get sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

end link

end Perennial.github_com.imdea_software.swiftpaxos
