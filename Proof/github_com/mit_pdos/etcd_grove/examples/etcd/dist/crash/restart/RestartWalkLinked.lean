/- I-W, I-F, I-B, I-S, I-R. Bootstrap at the member's restart seam. -/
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

@[expose] public section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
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

open Perennial.EtcdGrove.Robust (walAbsOfHist)

/-- I-W, I-F, I-B, I-S, I-R. The identity, log, directory and WAL facts
come from the same generation, at the configuration installed by Start. -/
theorem restart_linked (a : Inputs) (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hdata : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName),
      letI : GooseLocalGS etcdDistGF := atCtx L
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      let R := member c d bl i (pinInputs a)
      -- (W06 C2, as `BornOps.bb`) the generation's thread bound, `imgRestart.law`'s premise
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      R.cfgOk cfg →
      (∃ (M S : GName → GName → IProp etcdDistGF),
      (∀ (γd γf : GName),
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
            R.CodeD (atCtx L) γd γf }}
          (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
            (Val #(path.joinModel [cfg.DataDir', go!"member"])))
        {{ (err : GoInterface), RET #err;
            (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ (⌜err = GoInterface.nil⌝ ∗ M γd γf) }}) ∧
      dataR.bootstrapSnapshot.spec cfg M S ∧ dataR.bootstrapBackend.spec R (seamWI c d bl i L cfg) (seamDM c d bl i L) cfg { c.γ with reg := r } S true))
    (hloan : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (s : Loc) (j : Nat),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      let M := (seams G π bl c d i L γw γd γf).modeAt s j
      M.memOkS) :
    imgRestart.law (member c d bl i (pinInputs a)) (seams G π bl c d i) c d i := by
  intro L x cfg U E hL ht
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro hW hI hpok hc hcfg
  have hidd : memberIdD d i ∈ d.ids := by
    unfold memberIdD
    cases h : d.ids[i]? with
    | none =>
      have hn : memberIdD d i = W64 0 := by simp [memberIdD, List.getD, h]
      rw [hn] at hpok
      exact False.elim (hpok.1 rfl)
    | some x =>
      simpa only [List.getD, h, Option.getD] using List.mem_of_getElem? h
  obtain ⟨Hpne, Hpnd, Hp0, Hpid, Hplog, Hpdir⟩ := crashLawFacts_dist Hd bl hs.2.2 (memberIdD d i) hidd
  have Hvs : c.γ.vs = distPs d := hs.1.2.2.2.2.2.2.2.1
  have Hdir : ∀ f ∈ distPs d, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f) := by
    rw [hs.2.1.1]
    exact Hpdir
  obtain ⟨Hvsb, Hid, HidOk, Hcok, Hfnc, Hns, Hwd, Hlen⟩ := hcfg
  have Hbnd : threadBound etcdDistGF ≤ backend.rdPoolN := by
    change @ThreadGS.threadBound etcdDistGF L.goose_threadGS ≤ 2 ^ 28
    rw [ht]
    exact Nat.le_refl _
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
  ihave %hb := srvRaftLogInv_bootLen_pos ⟨c.γ, [], W64 0⟩ $$ Hrl
  ihave HW' : codeW c d bl i L γw γf $$ [HW]
  · iExactEq HW; rfl
  ihave ⟨HW, Hfacts⟩ := seams_facts c d bl i π (pinInputs a) L γw γd γf r x cfg hc.1 $$ [$HR $HW' $Hrcpt]
  ihave ⟨HW, Hrows⟩ := seam_code_rows c d bl i L γw γf $$ HW
  ihave ⟨HW, Hsd, -⟩ := seam_open_record c d bl i L γw γf $$ HW
  -- (WAL lead 72) the data store's floor registry, for `sdAt`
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
  let C := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
  let W := seamWI c d bl i L cfg
  let R := member c d bl i (pinInputs a)
  let DM := seamDM c d bl i
  let γ := {c.γ with reg := r}
  let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ c.γ.cl.bootLen ≤ (walLastRead w).commit
  let WOc := catchUpRecord C
  have H := restart_hyps c d bl i L cfg a r hWE hc hb hloc (hdata L cfg r ht hc)
  have hCU := walCatchUpCUG_linked R W C WOc cfg γ (restart_catch_laws c d bl i L cfg (pinInputs a))
  ihave Hboot := restartWalk_adapter R W DM WOc CU catchUpRelR cfg U γ (memberIdD d i) ρ (2 ^ 48 - 1)
    (dirD d) (distPs d) γw γd γf Hvs Hvsb Hp0 Hpid Hid HidOk Hdir Hcok Hfnc Hns Hwd Hlen
    (by change 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit; decide)
    (fun L γw => seamPr c d bl i L γw γf) (fun L γw => seamQo L γw γf) (seamQs d i)
    (fun L γf => letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf)
    (fun _ γf => floorNz γf)
    L hL (iprop(True)) Hbnd walkR.callees_linked true H hCU $$ [$Hpkg $Hrf]
  · iExactEq Hrcpt; rw [hLat]
  iexists γw, γd, γf, r, ρ, (iprop(True) : IProp etcdDistGF)
  isplit
  · ipureintro
    exact ⟨hk.1, hk.2, fun s j => ⟨seams_tkMono c d bl i π L γw γd γf s j,
        seams_rmOpt c d bl i π L γw γd γf s j, hloan L γw γd γf s j⟩,
      seams_bind c d bl i π L γw γd γf _ hc.1, seams_cb c d bl i π L γw γd γf, seams_hn c d bl i π L γw γd γf,
      seams_mem c d bl i π L γw γd γf r hrow.1⟩
  iframe Hrf Hreg Hfacts
  isplitl [Hboot]
  · rw [seams_walk c d bl i π (pinInputs a) rfl L γw γd γf r cfg hc.1]
    iExactEq Hboot; rfl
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
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
