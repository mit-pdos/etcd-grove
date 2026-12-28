/- zeldovich-4 (codex-1 #92 7693264432). **The selected restart walk at the member's tickets** (`restart_linkedSel`):
`imgRestartSel.law` at the member, its seams and the selected tickets `memberSelectedSeam`, the selected twin of
`RestartWalkLinked.restart_linked`. The walk is `restart_boot_Sel`'s hypotheses (`RestartHypsPrQ` at
`memberSelectedQd`, built here from the same producers) through `restartWalk_imgSel_of_hyps`; the facts are
`memberSelected_facts`, the ticket laws `memberSelected_mono`/`_rm`/`_bind`. Its inputs: `hso` (W06's
`storage.snapOpensOk`, `he.disk.2` at `Stage1.Ctx`) and `hOpenCertSel` (`⊢ openCertBRSel`, the first unproved
producer); the selected modes' member guarantee is `memberSelected_memOkSI`, at the install obligation `memberSelInst`
(the store's identity; its install is paid by the snapshot arm). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartHypsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartIdentityLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartLawsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalkAdapter
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDataLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberTicketLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove

section congr
open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `bootContractRCQ` reads its seam only through `Pb`/`Eb` and its tickets only through `Qb`. -/
theorem bootContractRCQ_congr {K K' : RestartSeam GF} {R : IProp GF}
    {cfg : go_etcd_io.etcd.server.v3.config.ServerConfig} {U : BootURLs} {γ : SrvRaft} {id : w64} {N : Nat}
    {dir : w64 → List GoString} {ρo : ReqNames} {rd : Bool}
    {Pr : ApplyNames → GMap GoString backend.BktData → IProp GF} {LkP : TLink GF → IProp GF}
    {HkOk : ApplyNames → backend.BParams → (backend.Data → IProp GF) → Prop} {qo : Option Qp}
    {T T' : ApplyNames → RestartSeam GF}
    (hPb : K.Pb = K'.Pb) (hEb : K.Eb = K'.Eb) (hQb : ∀ γA, (T γA).Qb = (T' γA).Qb) :
    bootContractRCQ K R cfg U γ id N dir ρo rd Pr LkP HkOk qo T =
      bootContractRCQ K' R cfg U γ id N dir ρo rd Pr LkP HkOk qo T' := by
  unfold bootContractRCQ
  rw [hPb, hEb]
  simp only [hQb]

end congr

end Perennial.EtcdGrove

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

variable [π : NetProtoGS]
namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

set_option maxHeartbeats 3200000 in
/-- I-W, I-F, I-B, I-S, I-R. **The selected restart walk at the member's tickets**: see the file header. -/
theorem restart_linkedSel [HasExt reflectExt] (a : Inputs) (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (hso : storage.snapOpensOk)
    (hOpenCertSel : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L) :
    imgRestartSel.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i
      (fun γA L γw γd γf => memberSelectedSeam c d bl i π a L γw γd γf γA) (memberSelInst c d bl i) := by
  intro L x cfg U E hL ht
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hW hI hpok hc hcfg
  haveI : ∀ γw γd, Persistent (memberReceipt (member c d bl i (pinInputs a)) L γw γd) := fun _ _ => by
    unfold memberReceipt memberInvU snapAvailR; infer_instance
  have hLat : atCtx L = L := by
    cases L; simp only [atCtx] at hL ⊢; subst hL; rfl
  iintro ⟨#Hpkg, #Hcf, Hcode⟩
  imod (restart_identity c d bl i (pinInputs a) L x E hs hI hpok) $$ [$Hcf $Hcode] with
    ⟨%γw, %γd, %γf, %r, %ρ, %hk, #Hrf, Hreg, HW, HD, HR, #Hrcpt⟩
  imodintro
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hrl, -⟩
  ihave %hbl := srvRaftLogInv_bootLen_pos ⟨c.γ, [], W64 0⟩ $$ Hrl
  ihave HW' : codeW c d bl i L γw γf $$ [HW]
  · iExactEq HW; rfl
  ihave ⟨HW, Hfacts⟩ := memberSelected_facts c d bl i π a L γw γd γf r x cfg hc.1 $$ [$HR $HW' $Hrcpt]
  ihave ⟨HW, Hrows⟩ := seam_code_rows c d bl i L γw γf $$ HW
  ihave ⟨HW, Hsd, -⟩ := seam_open_record c d bl i L γw γf $$ HW
  ihave ⟨HD, #Hfl⟩ := codeDBc_floorInv (memberDataNU c d bl i) (image c d bl) sameImage L γd γf
    (seamLbStar c d i L γf) $$ [HD]
  · iExactEq HD; rfl
  iunfold memberRowsD at Hrows
  icases Hrows with ⟨-, %hrow, -⟩
  have hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd := by
    obtain ⟨γs, h⟩ := hrow.1
    change c.γ.snapLoc (memberIdD d i) = some γs at h
    change c.γ.snapLoc (memberIdD d i) = some ((c.γ.snapLoc (memberIdD d i)).getD 0)
    rw [h]; rfl
  letI : MemStorReg etcdDistGF := ⟨r⟩
  let R := member c d bl i (pinInputs a)
  let W := seamWI c d bl i L cfg
  let C := memberDataNU c d bl i
  let DMs := fun L' : GooseLocalGS etcdDistGF =>
    restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L'
  let γ := { c.γ with reg := r }
  let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let WOc := catchUpRecord Cw
  let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
  obtain ⟨M, hTouchM, hSnap⟩ := restart_data_prefix c d bl i a L cfg hc
  let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
    dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ snapHB C L g ss)
  have hBoot := restart_backend_Sel c d bl i a L cfg r ht hb hc hso (hOpenCertSel L)
  have hH : RestartHypsPrQ R W (DMs L) WOc CU cfg γ (memberIdD d i) true (1 : Qp).half.half
      (fun ρo γA => srvPr { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
      (fun ρo Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γl⌝))
      (fun ρo γA P Hk => srvHkRowProp P { ρo.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.m0.1 Hk)
      (memberSelectedQd c d bl i a L) :=
    ⟨restart_wal_exist c d bl i (pinInputs a) L cfg hc,
     restart_wal_unsaved c d bl i (pinInputs a) L cfg hc,
     restart_wal_dirW c d bl i (pinInputs a) L cfg hc,
     restart_wal_open c d bl i (pinInputs a) L cfg hc,
     restart_toC c d bl i L cfg (pinInputs a) rfl,
     restart_rows c d bl i L cfg hbl,
     ⟨M, S, restart_touch c d bl i a L cfg hc M hTouchM, hSnap, hBoot⟩,
     restartDMBSel_memberWritable c d bl i a L cfg hc,
     restartDMBSel_snapDir c d bl i a L cfg r hc hloc⟩
  let PrR := fun (L : GooseLocalGS etcdDistGF) γw => seamPr c d bl i L γw γf
  let QoR := fun (L : GooseLocalGS etcdDistGF) γw => seamQo L γw γf
  let SdR : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF := fun L γf =>
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf
  let HnR : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF := fun _ γf => floorNz γf
  have hLb : seamLbStar c d i L γf = codeLbStar c d i (pinInputs a) L γf := by
    funext j; simp only [seamLbStar, codeLbStar, walLbN, pinInputs]
  have hPb : (seams G π bl c d i L γw γd γf).Pb =
      (KSwalk R W DMs PrR QoR (seamQs d i) SdR HnR cfg γ (memberIdD d i) L γw γd γf).Pb := by
    rw [seams_walk c d bl i π (pinInputs a) rfl L γw γd γf r cfg hc.1]; rfl
  have hEb : (seams G π bl c d i L γw γd γf).Eb =
      (KSwalk R W DMs PrR QoR (seamQs d i) SdR HnR cfg γ (memberIdD d i) L γw γd γf).Eb := by
    rw [seams_walk c d bl i π (pinInputs a) rfl L γw γd γf r cfg hc.1]; rfl
  have hQb : ∀ γA : ApplyNames, (memberSelectedSeam c d bl i π a L γw γd γf γA).Qb =
      (KSwalk R W (fun L' => { (DMs L') with Qd := memberSelectedQd c d bl i a L γA }) PrR QoR (seamQs d i) SdR HnR
        cfg γ (memberIdD d i) L γw γd γf).Qb := by
    intro γA
    rw [memberSelected_walk c d bl i π a L γw γd γf r γA cfg hc.1]
    simp only [KSwalk, DMs, seamDM, restartDMB, restartDMBSel, hLb]
    rfl
  have hCU := walCatchUpCUG_linked R W Cw WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  ihave Hboot := restartWalk_imgSel_of_hyps R W DMs WOc CU catchUpRelR c d bl i Hd hs cfg U r ρ γw γd γf hcfg hpok
    PrR QoR (seamQs d i) SdR HnR L hL ht (iprop(True))
    walkR.callees_linked bootstrappedCluster.wp_FinalizePr (memberSelectedQd c d bl i a L) hH hCU
    $$ [$Hpkg $Hrf]
  · iExactEq Hrcpt; rw [hLat]
  iexists γw, γd, γf, r, ρ, (iprop(True) : IProp etcdDistGF)
  isplit
  · ipureintro
    exact ⟨hk.1, hk.2.1, fun γA s j => ⟨memberSelected_mono c d bl i π a L γw γd γf γA s j,
        memberSelected_rm c d bl i π a L γw γd γf γA s j,
        memberSelected_memOkSI c d bl i π a L γw γd γf γA s j⟩,
      fun γA => memberSelected_bind c d bl i π a L γw γd γf γA _ hc.1,
      seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf,
      seams_mem c d bl i π L γw γd γf r hrow.1⟩
  iframe Hrf Hreg
  isplitl [Hboot]
  · iExactEq Hboot
    first
      | exact bootContractRCQ_congr hPb.symm hEb.symm (fun γA => (hQb γA).symm)
      | exact bootContractRCQ_congr hPb hEb hQb
  isplitr
  · ipureintro; trivial
  isplitr [Hfacts]
  swap
  · iExactEq Hfacts; rfl
  simp only [seams]
  isplitl [HW]
  · iexact HW
  isplitl [HD]
  · iExactEq HD; rfl
  isplitl [Hsd]
  · dsimp only [seamWI]
    isplitl [Hsd]
    · iExactEq Hsd; rfl
    · iExactEq Hfl; rfl
  isplitr
  · iapply memStorCells_empty
  iexact Hrl
/-- I-M. **`hypsSel` with its walk input discharged** (`himg := restart_linkedSel`, W06's `hso := he.disk.2`), at the
member's pinned inputs: the selected instance's `ImgR.Hyps` over `hOpenCertSel` (the first unproved producer) and
`hSnapSel` (codex-1's snapshot input); the selected modes' member guarantee is `memberSelected_memOkSI`. -/
theorem hypsSelW [HasExt reflectExt] (a : Inputs) (hKS : a.seams = seams G π bl c d i) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (h : StoreLaws (member c d bl i (pinInputs a)))
    (hns : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        ((pinInputs a).seams L γw γd γf).Sd ((pinInputs a).seams L γw γd γf).Pr
        ((pinInputs a).seams L γw γd γf).Qo)
    (hOpenCertSel : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ⊢ openCertBRSel (memberDataNU c d bl i) L)
    (hSnapSel : snapSel.law (pinInputs a).seams (memberTickets c d bl i (pinInputs a)) (memberSelInst c d bl i))
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hf : newServerFresh.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i)
    (hst : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i (pinInputs a))) c d bl i (wt := false))
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) :
    ImgR.Hyps (member c d bl i (pinInputs a)) c d bl i := by
  have himg := restart_linkedSel c d bl i a Hd hs hb he.disk.2 hOpenCertSel
  rw [← hKS] at himg
  exact hypsSel c d bl i (pinInputs a) Hd Hcls hb he hs h hns himg hSnapSel hCK hf hst hcU hcR

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
