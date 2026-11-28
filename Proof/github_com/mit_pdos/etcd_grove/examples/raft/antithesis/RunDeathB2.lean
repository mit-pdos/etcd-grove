/-
Lean-first (no Rocq counterpart). #33 parity B2: pieces of `Cluster.run.specB2`'s death path (the node
goroutine leaving its loop with `n.dead` set, `driver.go`'s `run`): the kill's view step through the
run's invariant (`view_killB2`, over the Sim's reportless `AntSim.antSim_kill_in`): the node's view
stops (`alive := false`), nothing else moves, as `nodeOwnB2 … .down`'s killed arm and the restart's
`boot` (`antSim_bootR_in`, `(V n).alive = false`) read it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RunInMaskB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Sim.CarryD

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **A node's kill, in the run's invariant** (`antSim_kill_in`, reportless): in a run with restarts and
synchronous storage, node `j`'s view stops (`alive := false`); nothing else moves. A share of the run's
liveness rules out the invariant's over arm. -/
theorem view_killB2 (h_vu : view_update.law (GF := GF)) (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N)
    (q : Qp) (v : AntSim.NodeView) (hre : γ.mode.Restarts' = true) (has : γ.mode.Async' = false) :
    antClusterB2 (GF := GF) c γ ∗ viewFrag γ.toAntNames j v ∗ runLive γ q ⊢
      |={⊤}=> viewFrag γ.toAntNames j { v with alive := false } ∗ runLive γ q := by
  iintro ⟨#Hc, Hv, Hl⟩
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, #Hinv, -, -, -, -, -, -,
    %Hb2⟩
  have hrs : γ.R.drv.restarts = true := by rw [Hmode.2.2.2.2.2.2]; exact hre
  iinv Hinv with >Hi Hclose
  iunfold antInvB2 at Hi
  icases Hi with (Hi | Hover)
  · iunfold antOpenB2 at Hi
    icases Hi with ⟨%evs, %S, %V, %net, %xnet, %G0, Hstr, Hviews, Hnet, Hxnet, %Hpure, #HF0⟩
    imod h_vu (⊤ \ ↑antN) γ.toAntNames j V v { v with alive := false } $$ [Hv Hviews] with
      ⟨%HVj, Hv, Hviews⟩
    · iframe Hv Hviews
    obtain ⟨⟨hP, hA, hB, hCB, hC⟩, hL, hG0, hlogs⟩ := Hpure
    have hin := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has Hb2.2.2.2.2.1 S V net xnet hA
    subst HVj
    have hA' := AntSim.antSim_kill_in AntSim.mskB2
      (by simp [LE.le, AntSim.SimMask.Le, AntSim.RnMode.Le, AntSim.NodeK.Le, AntSim.BLe])
      γ.R γ.dec S V net xnet G0 j hin hrs hA hL hG0
    imod Hclose $$ [Hstr Hviews Hnet Hxnet] with -
    · inext
      iunfold antInvB2
      ileft
      iunfold antOpenB2
      iexists evs, S, AntSim.setV V j { V j with alive := false }, net, xnet, G0
      iframe Hstr Hviews Hnet Hxnet HF0
      ipureintro
      refine ⟨⟨hP, hA', hB, hCB, hC⟩, hL, AntSim.globalOkV_congr hG0 (AntSim.diskVote_setV rfl rfl), ?_⟩
      intro i
      unfold AntSim.setV
      split
      · exact hlogs j
      · exact hlogs i
    imodintro
    iframe Hv Hl
  · iexfalso
    iapply runLive_excl γ q
    iframe Hl Hover

end proof

end AntHarness
end EtcdGrove
end Perennial
