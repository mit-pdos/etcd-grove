/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__propose.lean`: `RawNode.Propose`
with the proposal's raft resources (`propOk`; `RecvEndR` at `propMsg`, a dropped proposal its
`r' = r` arm), the view noted (`view_input`), the entries of an accepted proposal built (unread
without batching), the drain from its loop head (`Reach.input`, through `input`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__propose
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__input
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessStep
public import Proof.go_etcd_io.raft.v3.LemmasEnts

public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.SpecsB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__tick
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

/-- `RawNode.Propose`'s message is `AntSim.propMsg`. -/
theorem absMsg_propose (id : w64) (data : List w8) :
    absMsg .propose { propMsgM with From' := id } [propEntryM data] = AntSim.propMsg id data := by
  rfl

theorem node.propose.wp_proof
    (wp_Propose : RawNode.Propose.apiSpec (GF := GF) (hG := hG))
    (wp_input : node.input.spec (GF := GF) (hG := hG))
    (h_bp : rnBudget_persistent.law (GF := GF) (hG := hG))
    (h_vu : view_update.law (GF := GF) (hG := hG))
    (h_lo : nodeLive_over.law (GF := GF) (hG := hG))
    (msk : AntSim.SimMask) (h_quiet : antSim_quiet_in.law msk) (h_mask : runInMask.law msk) :
    node.propose.spec (GF := GF) (hG := hG) := by
  intro _ c γ n j v q sl data
  wp_start as ⟨#Hc, #Hn, Hown, Had, Htok, %Hb1, #Hdata, Hprop⟩
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold antCluster at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, #Hcfg, %Hcok, %Hmode, #Hr, #Hrec, #Hro, #Hnodes, #Hstop, #Hbc,
    #Hnj, #Hmu, #Hinv, %Hfits, #Hpm⟩
  icases nodeOwn_idle_open h_bp c γ j n v $$ Hown with
    ⟨%rn, %rs, Hrnf, Hraw, Htc, #Hb, %Hst, Hcause, Hv, Hl, %Hpr, Hclose⟩
  obtain ⟨hrv, hI, hP, hN, hk⟩ := Hpr
  obtain ⟨hs, hcc, hfw, has⟩ := rMd_flags Hmode.2 Hb1
  iunfold propOk at Hprop
  icases Hprop with ⟨#Hpd, Htk, %Hmd⟩
  wp_auto
  wp_apply wp_Propose γ.R.md hs hcc hfw has γ.raft.raftNames rn (AntSim.nodeId j) rs v.r [] v.r.p.log.length sl data
      Hst.1 $$ [$Hrpkg $Hraw $Hdata $Hpd $Htk] as %err %r' %ip' ⟨Hraw, Herr, %Hend⟩
  · ipureintro; exact Hmd
  obtain ⟨hPE, hip⟩ := Hend γ.R.md rfl
  have hPE' := hPE (AdmFold γ.dec γ.R.c0)
  rw [absMsg_propose, hk] at hPE'
  ihave #Hsw : □ (∀ m, ⌜AntSim.Input.propose data = .recv m⌝ -∗ sentW (GF := GF) γ m) $$ []
  · imodintro; iintro %m %h; cases h
  ihave #Hsx : □ (∀ x, ⌜AntSim.Input.propose data = .recvX x⌝ -∗ xsentW (GF := GF) γ x) $$ []
  · imodintro; iintro %x %h; cases h
  imod view_input h_vu h_lo msk h_quiet h_mask γ j v (.propose data) Hmode Hb1 trivial hI (fun m h => by cases h)
      (fun x h => by cases h) $$ [Hv Hl] with ⟨%net₀, %xnet₀, Hv, Hl, #Hlb, #Hxlb, -⟩
  · iframe Hinv Hsw Hsx Hv Hl
  ihave Hco := causeOwn_noRecv (GF := GF) γ j v (.propose data)
    (by simp only [AntSim.Input.byE]; decide)
  have hR : AntSim.Reach γ.R γ.dec (AdmFold γ.dec γ.R.c0) net₀ xnet₀ j (v.noteInput (.propose data))
      r' :=
    AntSim.Reach.input _ (.propose data) r' hI rfl rfl rfl (fun m h => by cases h)
      (fun x h => by cases h) hPE'
  have hip' : ip' = lcpLen v.r.p.log r'.p.log := by
    rw [hip]; exact Nat.min_eq_right (lcpLen_le_left _ _)
  ihave Hown := Hclose $$ %rs %r' %ip' %(.propose data) %net₀ %xnet₀ %([] : List XMsg) %null Hrnf Hraw
    %(⟨rfl, rfl, rfl, rsView_noteInput (.propose data) hrv rfl rfl rfl rfl rfl rfl, hR, hip',
      .inr (.inr (.inr (.inl rfl))), viewNormal_noteInput hN (fun _ h => by cases h)⟩)
    Htc Hcause Hv Hl Hlb Hxlb Hco
  iclear Herr
  have hin : ∀ sl', _ := fun sl' => wp_input c γ n j (v.noteInput (.propose data)) net₀ xnet₀ r' [] q sl'
  rw [show (v.noteInput (.propose data)).byE = go!"propose" from rfl] at hin
  cases err with
  | nil =>
    try wp_auto
    wp_apply wp_slice_literal_ex (V := Loc)
    wp_alloc l0 as Hl0
    wp_auto
    iexists [l0]
    isplitr
    · ipureintro; rfl
    iintro %slp ⟨Hsl, Hsl_cap⟩
    try wp_auto
    wp_apply hin _ $$ [$Hpkg $Hc $Hn $Hown $Had $Htok] as %v' ⟨Hown, Had, Htok, %Hby⟩
    · ipureintro; exact Hb1
    try wp_auto
    iapply HΦ
    iframe Hown Had Htok
    ipureintro; exact Hby
  | ok ei =>
    try wp_auto
    wp_apply hin _ $$ [$Hpkg $Hc $Hn $Hown $Had $Htok] as %v' ⟨Hown, Had, Htok, %Hby⟩
    · ipureintro; exact Hb1
    try wp_auto
    iapply HΦ
    iframe Hown Had Htok
    ipureintro; exact Hby

/-- A one-entry slice, read-only, of a read-only entry. -/
theorem entsRO_one (s : GoSlice) (l : Loc) (e : EntryM) :
    s ↦*□ [l] -∗ entRO (GF := GF) l e -∗ entsRO s [e] := by
  unfold entsRO entsPts
  iintro #Hs #He
  iexists [l]
  iframe Hs
  iapply BigSepL2.bigSepL2_singleton.2
  iexact He

theorem node.propose.wp_proofB2
    (wp_Propose : RawNode.Propose.apiSpec (GF := GF) (hG := hG))
    (wp_input : node.input.specB2 (GF := GF) (hG := hG))
    (h_bp : rnBudget_persistent.law (GF := GF) (hG := hG))
    (h_vu : view_update.law (GF := GF) (hG := hG)) :
    node.propose.specB2 (GF := GF) (hG := hG) := by
  intro _ c γ n j v q sl data
  wp_start as ⟨#Hc, #Hn, Hown, Hex, Htok, %Hdr, #Hdata, Hprop⟩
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
  iunfold propOk at Hprop
  icases Hprop with ⟨#Hpd, Htk, %Hmd⟩
  wp_auto
  wp_apply wp_Propose γ.R.md hs hcc hfw hasR γ.raft.raftNames rn (AntSim.nodeId j) rs v.r [] v.r.p.log.length sl data
      hTr $$ [$Hrpkg $Hraw $Hdata $Hpd $Htk] as %err %r' %ip' ⟨Hraw, Herr, %Hend⟩
  · ipureintro; exact Hmd
  obtain ⟨hPE, hip⟩ := Hend γ.R.md rfl
  have hPE' := hPE (AdmFold γ.dec γ.R.c0)
  rw [absMsg_propose, hk] at hPE'
  ihave #Hsw : □ (∀ m, ⌜AntSim.Input.propose data = .recv m⌝ -∗ sentW (GF := GF) γ.toAntNames m) $$ []
  · imodintro; iintro %m %h; cases h
  ihave #Hsx : □ (∀ x, ⌜AntSim.Input.propose data = .recvX x⌝ -∗ xsentW (GF := GF) γ.toAntNames x) $$ []
  · imodintro; iintro %x %h; cases h
  iunfold nodeExitB2 at Hex
  icases Hex with ⟨Hl, Had⟩
  imod view_inputB2 h_vu c γ j q v (.propose data) (by simp [AntSim.Input.InMask]) hI hm hparts
      (fun m h => by cases h) (fun x h => by cases h)
      $$ [Hv Hl] with ⟨%net₀, %xnet₀, Hv, Hl, #Hlb, #Hxlb, -⟩
  · iframe Hc Hsw Hsx Hv Hl
  ihave Hco := causeOwn_noRecv (GF := GF) γ.toAntNames j v (.propose data)
    (by simp only [AntSim.Input.byE]; decide)
  have hR : AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net₀ xnet₀ j
      (v.noteInput (.propose data)) r' :=
    AntSim.ReachIn.input _ (.propose data) r' (by simp [AntSim.Input.InMask]) hI rfl rfl rfl
      (fun m h => by cases h) (fun x h => by cases h) hPE'
  have hip' : ip' = lcpLen v.r.p.log r'.p.log := by
    rw [hip]; exact Nat.min_eq_right (lcpLen_le_left _ _)
  ihave Hown := Hclose $$ %rs %r' %ip' %(.propose data) %net₀ %xnet₀ %([] : List XMsg) %null Hrnf Hraw
    %(⟨rfl, rfl, rfl, Int.le_refl _, rsView_noteInput (.propose data) hrv rfl rfl rfl rfl rfl rfl, hR, hip',
      .inl (.inr (.inr (.inr (.inl rfl)))), viewNormal_noteInput hN (fun _ h => by cases h)⟩)
    Htc Hcause Hv Hlb Hxlb Hco
  ihave Hex : nodeExitB2 (GF := GF) c γ q $$ [Hl Had]
  · iunfold nodeExitB2; iframe Hl Had
  iclear Herr
  cases err with
  | nil =>
    try wp_auto
    wp_apply wp_slice_literal_ex (V := Loc)
    wp_alloc l0 as Hl0
    wp_auto
    iexists [l0]
    isplitr
    · ipureintro; rfl
    iintro %slp ⟨Hsl, -⟩
    imod ownSlice_persist $$ Hsl with #Hsl
    ihave #cN : cellRO (GF := GF) null (W64 0) $$ []
    · unfold cellRO; ileft; ipureintro; exact ⟨rfl, rfl⟩
    ihave #cY : cellRO (GF := GF) null (W32 0 : raftpb.EntryType) $$ []
    · unfold cellRO; ileft; ipureintro; exact ⟨rfl, rfl⟩
    imod entOwn_of_struct l0 (⟨zero_val _, null, null, null, sl, slice.nil, 0⟩ : raftpb.Entry) ((EntryM.mk (W64 0) (W64 0) (W32 0) data) : EntryM) ⊤ rfl $$ [Hl0] with Ho
    · iframe Hl0
      simp only
      iframe cY Hdata
      isplitl []
      · iexact cN
      iexact cN
    imod entOwn_freeze $$ Ho with #Ho
    ihave #Hes := entsRO_one _ l0 _ $$ Hsl Ho
    try wp_auto
    have hin := fun sl' => wp_input c γ n j (v.noteInput (.propose data)) net₀ xnet₀ r' [] q sl'
      [(EntryM.mk (W64 0) (W64 0) (W32 0) data)]
    rw [show (v.noteInput (.propose data)).byE = go!"propose" from rfl] at hin
    wp_apply hin _ $$ [$Hpkg $Hc $Hn $Hown $Hes $Hex $Htok] as %v' ⟨Hown, Hex, Htok, %Hby⟩
    · ipureintro; exact Hdr
    try wp_auto
    iapply HΦ
    iframe Hown Hex Htok
    ipureintro; exact Hby
  | ok ei =>
    ihave #Hes : entsRO (GF := GF) slice.nil [] $$ []
    · iapply entsPts_nil
    try wp_auto
    have hin := wp_input c γ n j (v.noteInput (.propose data)) net₀ xnet₀ r' [] q slice.nil []
    rw [show (v.noteInput (.propose data)).byE = go!"propose" from rfl] at hin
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
