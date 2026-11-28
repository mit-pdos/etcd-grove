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

/-- **A drained node between inputs** (`nodeOwn_drained_idle`'s, under B2): after an input not a
message's, the cause cell is `nil`. -/
theorem nodeOwnB2_drained_idle (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (h : v.byE ≠ go!"recv") :
    nodeOwnB2 (GF := GF) c γ j n v .drained ⊢ nodeOwnB2 c γ j n v .idle := by
  have hco : ∀ cl, causeOwn (GF := GF) γ.toAntNames j v cl = pendingCause cl none := by
    intro cl; unfold causeOwn; simp only [h, false_and, ↓reduceIte]
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iintro ⟨%dead, %d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩
  iexists dead, d, rn, ms, hsl, cl, csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro; exact ⟨Hpure.1, Or.inr (Hpure.2.1.resolve_left (by simp)), Hpure.2.2⟩
  iexists si, rs, qs, ip, r, x, g, D, hn
  iframe Hstor Hraw Hgv Hdg Htlb Hbud Hmem Hhsro
  isplitr
  · ipureintro; exact Hsto
  isplitr
  · ipureintro; exact Hsh
  cases dead
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hrest with ⟨Hslot, %Hrv, #Hcs, #Hrq, %Hc0, %Hph, Hco⟩
    rw [hco]
    iunfold pendingCause at Hco
    icases Hco with (%Hnil | ⟨%g', %m, %Hc, -⟩)
    · iframe Hslot Hcs Hrq
      ipureintro
      exact ⟨Hrv, Hc0, Hph.1, Hph.2.1, Hnil.1, Hph.2.2.1, Hph.2.2.2.1, Hph.2.2.2.2⟩
    · exfalso; exact absurd Hc.2 (by simp)
  · simp only [↓reduceIte]
    iexact Hrest

/-- **A node's kill flag, read** (`run`'s loop condition): taken out of its state and put back. -/
theorem nodeOwnB2_dead (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (ph : Phase) :
    nodeOwnB2 (GF := GF) c γ j n v ph ⊢ ∃ dead : Bool, n.[H.node, go!"dead"] ↦ dead ∗
      (n.[H.node, go!"dead"] ↦ dead -∗ nodeOwnB2HD c γ j n v ph none dead) := by
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD killOwn
  iintro ⟨%dead, %d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, ⟨Hdead, Hfuse⟩, Hrest⟩
  iexists dead
  iframe Hdead
  iintro Hdead
  iexists d, rn, ms, hsl, cl, csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hdead Hfuse Hrest

/-- **A node's state with its kill flag known, as `nodeOwnB2`.** -/
theorem nodeOwnB2HD_own (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (ph : Phase) (dead : Bool) :
    nodeOwnB2HD (GF := GF) c γ j n v ph none dead ⊢ nodeOwnB2 c γ j n v ph := by
  unfold nodeOwnB2 nodeOwnB2H
  iintro H
  iexists dead
  iexact H

/-- **A dead node's goroutine leaves its state for the restarter** (`Cluster.run`'s death path): the
view stops (`view_killB2`), the `RawNode` gives its id's vacancy back (`rawNode_vacate.law`), raft's
durable ghost at the disk is the client's `raftState` again (`raftState_open_rn.law`, the term
budget's bound lowered to the durable term), the bookkeeping fields kept (`nodeFieldsB2`), raft's
static facts from the cluster (`raftStaticB2`): the killed arm of `nodeOwnB2 … .down`. -/
theorem nodeOwnB2_vacate (h_vu : view_update.law (GF := GF))
    (h_vac : rawNode_vacate.law (GF := GF) (hG := hG)) (h_rso : raftState_open_rn.law (GF := GF) (hG := hG))
    (h_tle : rnTermLB_le.law (GF := GF) (hG := hG))
    (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView) (q : Qp) :
    antClusterB2 (GF := GF) c γ ∗ runLive γ q ∗ notCrashed ∗ nodeOwnB2HD c γ j n v .idle none true ⊢
      |={⊤}=> notCrashed ∗ runLive γ q ∗ nodeOwnB2 c γ j n { v with alive := false } .down ∗
        ⌜γ.mode.Restarts' = true⌝ := by
  iintro ⟨#Hc, Hl, Hnc, Hown⟩
  ihave %Hdr := antClusterB2_drainB2 c γ $$ Hc
  ihave #Hst := antClusterB2_static c γ $$ Hc
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r0, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hγ, -⟩
  iunfold nodeOwnB2HD at Hown
  icases Hown with ⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, Hbud, %Hsh, Hmem, #Hhsro, -⟩
  have hre : γ.mode.Restarts' = true := by
    cases h : γ.mode.Restarts'
    · exact absurd (Hpure.2.2 h).1 (by simp)
    · rfl
  have has : γ.mode.Async' = false := by
    cases h : γ.mode.Async'
    · rfl
    · have := Hmode.1.2.2.2.2.2.2.2.2.1 h; rw [Hdr.2.2.2.2.2.1] at this; cases this
  imod view_killB2 h_vu c γ j q v hre has $$ [Hc Hv Hl] with ⟨Hv, Hl⟩
  · iframe Hc Hv Hl
  imod h_vac γ.R.md γ.raft rn (AntSim.nodeId j) rs r qs ip x g ⊤ CoPset.subseteq_top $$ Hnc Hraw Hgv
    with ⟨Hnc, Hvac⟩
  ihave Htl := h_tle γ.raft rs.tc D.term Hsh.2 $$ Htlb
  ihave Hrs := (h_rso γ.raft (AntSim.nodeId j) D).2 $$ [Hdg Htl Hbud]
  · iframe Hdg Htl Hbud
  iunfold nodeMemB2 at Hmem
  icases Hmem with ⟨%items, %mhs, %rhs, %wip, %aip, %wsl, %asl, %wls, %als, %jobs, %ajobs, %ow, %oa, %hm,
    %rh, Hit, Hmhs, -, Hrhs, -, Hwr, -, -, -, Hinf, Hwip, -, Happs, -, -, -, Happl, Haip, -, Hres, Hcfs,
    Hcb, -⟩
  imodintro
  iframe Hnc Hl
  isplitl; rotate_left
  · ipureintro; exact hre
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iexists true, d, rn, ms, hsl, cl, csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro
    exact ⟨Hpure.1, Or.inl rfl, fun h => absurd (hre ▸ h) (by simp)⟩
  dsimp only
  isplitl [Hit Hmhs Hrhs Hwr Hinf Hwip Happs Happl Haip Hres Hcfs Hcb]
  · iunfold nodeFieldsB2
    iexists W64 items, mhs, rhs, _, _, wsl, asl, slice.nil, ow.isSome, oa.isSome, W64 0, W64 0
    iframe Hit Hmhs Hrhs Hwr Hinf Hwip Happs Happl Haip Hres Hcfs Hcb
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hre, Hpure.2.1.resolve_left (by simp)⟩
  iunfold restartRaft
  iunfold raftStaticB2 at Hst
  icases Hst with ⟨#Hconf0, ⟨%Nr, #Hcl, #Hfit⟩, %Hsp⟩
  iexists x, D
  iframe Hvac Hrs Hconf0
  isplitr
  · ipureintro; exact Hsh.1
  isplitr
  · iexists Nr; iframe Hcl Hfit
  ipureintro
  obtain ⟨-, -, -, hrb, hN, htr, hmd⟩ := Hγ
  obtain ⟨h1, h2, h3, h4, h5⟩ := Hsp
  exact ⟨h1, h2, h3, h4, htr, h5, hmd, hrb, hN⟩

end proof

end AntHarness
end EtcdGrove
end Perennial
