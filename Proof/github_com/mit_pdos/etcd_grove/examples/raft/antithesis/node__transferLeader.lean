/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__transferLeader.lean`:
`RawNode.TransferLeader` at a run with transfers (`TransferEndR`: the Sim's `InputStep .transfer`, the
log kept), the view noted (`view_input`, an input the mask admits with `msk.md.transfer`), the drain
from its loop head (`Reach.input`, through `input`, by `transfer`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessStep

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__input
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__transferLeader
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.IdleOpenB2
@[expose] public section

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
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

theorem node.transferLeader.wp_proofB2
    (wp_TL : RawNode.TransferLeader.apiSpec (GF := GF) (hG := hG))
    (wp_input : node.input.specB2 (GF := GF) (hG := hG))
    (h_bp : rnBudget_persistent.law (GF := GF) (hG := hG))
    (h_vu : view_update.law (GF := GF) (hG := hG)) :
    node.transferLeader.specB2 (GF := GF) (hG := hG) := by
  intro _ c γ n j v q to
  wp_start as ⟨#Hc, #Hn, Hown, Hex, Htok, %Hdr, %Htr⟩
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r0, %ns, %stop, -, -, %Hmode, -, -, -, -, -, -, -, -, -, -, -, -, -, %Hγ, -⟩
  have hTr : γ.raft.raftNames.reTrace = none := Hγ.2.2.2.2.2.1
  have has : γ.mode.Async' = false := async_off_b2 Hmode.1 Hdr
  have hbt : γ.mode.Batch' = false := Hdr.2.2.2.2.2.2
  icases nodeOwnB2_idle_open h_bp c γ j n v has hbt $$ Hown with
    ⟨%rn, %rs, Hrnf, Hraw, Htc, #Hb, Hcause, Hv, %Hpr, Hclose⟩
  obtain ⟨hrv, hI, hP, hN, hk, hm, hparts⟩ := Hpr
  obtain ⟨hs, hcc, hfw, hasR⟩ := rMd_flags_b2s Hmode.2 Hdr has
  have htmd : γ.R.md.transfer = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hTr', -⟩ := Hmode.1
    rw [Hmode.2.2.2.2.2.1]; exact hTr' Htr.1
  try wp_auto
  wp_apply wp_TL γ.R.md hs hcc hfw hasR γ.raft.raftNames rn (AntSim.nodeId j) rs v.r [] v.r.p.log.length to
      (fun md h => h ▸ htmd)
      (fun _ _ => Htr.2.elim fun i hi => hi ▸ Hγ.2.2.1 i) hTr $$ [$Hrpkg $Hraw] as %r' ⟨Hraw, %Hend⟩
  have hTE := Hend γ.R.md rfl
  ihave #Hsw : □ (∀ m, ⌜((.transfer to) : AntSim.Input) = .recv m⌝ -∗ sentW (GF := GF) γ.toAntNames m) $$ []
  · imodintro; iintro %m %h; cases h
  ihave #Hsx : □ (∀ x, ⌜((.transfer to) : AntSim.Input) = .recvX x⌝ -∗ xsentW (GF := GF) γ.toAntNames x) $$ []
  · imodintro; iintro %x %h; cases h
  iunfold nodeExitB2 at Hex
  icases Hex with ⟨Hl, Had⟩
  imod view_inputB2 h_vu c γ j q v (.transfer to) (by simp [AntSim.Input.InMask, AntSim.mskB2]) hI hm hparts
      (fun m h => by cases h) (fun x h => by cases h)
      $$ [Hv Hl] with ⟨%net₀, %xnet₀, Hv, Hl, #Hlb, #Hxlb, -⟩
  · iframe Hc Hsw Hsx Hv Hl
  ihave Hco := causeOwn_noRecv (GF := GF) γ.toAntNames j v (.transfer to) (by simp only [AntSim.Input.byE]; decide)
  have hip' : v.r.p.log.length = lcpLen v.r.p.log r'.p.log := by
    rw [transferEndR_log hTE, lcpLen_self]
  have hR : AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net₀ xnet₀ j (v.noteInput (.transfer to)) r' :=
    AntSim.ReachIn.input _ (.transfer to) r' (by simp [AntSim.Input.InMask, AntSim.mskB2]) hI rfl rfl rfl
      (fun m h => by cases h) (fun x h => by cases h) hTE
  ihave Hown := Hclose $$ %rs %r' %v.r.p.log.length %(.transfer to) %net₀ %xnet₀ %([] : List XMsg) %null Hrnf Hraw
    %(⟨rfl, rfl, rfl, Int.le_refl _, rsView_noteInput (.transfer to) hrv rfl rfl rfl rfl rfl rfl, hR, hip',
      .inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))), viewNormal_noteInput hN (fun _ h => by cases h)⟩)
    Htc Hcause Hv Hlb Hxlb Hco
  ihave Hex : nodeExitB2 (GF := GF) c γ q $$ [Hl Had]
  · iunfold nodeExitB2; iframe Hl Had
  ihave #Hes : entsRO (GF := GF) slice.nil [] $$ []
  · iapply entsPts_nil
  try wp_auto
  have hin := wp_input c γ n j (v.noteInput (.transfer to)) net₀ xnet₀ r' [] q slice.nil []
  rw [show (v.noteInput (.transfer to)).byE = go!"transfer" from rfl] at hin
  wp_apply hin $$ [$Hpkg $Hc $Hn $Hown $Hes $Hex $Htok] as %v' ⟨Hown, Hex, Htok, %Hby⟩
  · ipureintro; exact Hdr
  try wp_auto
  iapply HΦ
  iframe Hown Hex Htok
  ipureintro; exact Hby

end proof

end AntHarness
end EtcdGrove
end Perennial
