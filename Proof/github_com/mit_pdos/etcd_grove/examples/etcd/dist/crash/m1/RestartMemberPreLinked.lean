/- The deployment supplies the guarded bootstrap hypotheses. The directory
   probe borrows the selected writer and returns the same named writer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBootstrapPreLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartHypsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartIdentityLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartLawsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4SelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage
/-- `restartPreH_memberWritable` for any predicate of the error (p2-su-err). -/
theorem restartPreH_memberWritableErr (E : GoInterface → IProp etcdDistGF) [hPE : ∀ e, Persistent (E e)] (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hWrite : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr E (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    ∀ ρ γA, dataR.memberWritable.specErr E (hG := ⟨G, atCtx L⟩)
      { (restartDMBSel (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L)
        with Qd := memberSelectedRestartQdDf c d bl i a L ρ γA } cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : ∀ γf j, Timeless (codeLbStar c d i (pinInputs a) L γf j) := codeLbStar_timeless c d i a L
  let cD := memberDataNU c d bl i
  let lb := codeLbStar c d i (pinInputs a)
  have hdd : cD.dd = cfg.DataDir' := hc.1.symm
  intro ρ γA γd γf γB i0 D
  simp only [memberSelectedRestartQdDf, selectedRestartQdDf, selectedRestartQd, selectedRestartActiveAt]
  iintro %Φ ⟨#Hpkg, Hdf, ⟨⟨%g, %u, %r, %hx, #Hs, Hv, #Hrh⟩, Hmem⟩, Hrd, Hnz, HclB, Hlb, Hsn⟩ HΦ
  let owner := some ρ
  ihave #Hh := dataStoreB_hand cD (image c d bl) sameImage L g γd γf (lb L γf) $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #Hp0, -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  have hlen : (Fs.child cD.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    have hddLen : cD.dd.length < 3800 := hst.2.2.1
    simp only [Fs.child, List.length_append, List.length_cons, h6]
    omega
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_open (owner := owner) cD sameImage L g γd γf (lb L γf) $$ [Hrep Hv]
    with ⟨%R, %jd, %jm, %h, %q, %hr, #HpR, #Hm, Hh, Ht, Hq, Hrep, Hv⟩
  · iframe Hrep Hv
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  ihave %eR := dataPin_agreeB g.γR R0 R $$ Hp0 HpR
  subst R0
  ihave #Hp := rootPathB L R cD.dd jd hr.2 hr.1
  icases Robust.osPathS_cleanAbsT R cD.dd _ jd $$ Hp with ⟨-, %hcl⟩
  icases Fs.osPathS_callKey R cD.dd _ jd $$ Hp with ⟨-, %hkey⟩
  ihave Hq := Fs.osCallPerm_congr q (hkey go!"member").symm $$ Hq
  ihave #HL := bornRunProbe_lend (owner := owner) cD (image c d bl) sameImage L g γd γf (lb L γf) jm $$ Hs
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  rw [← hdd, WalFs.join_child hcl Robust.nameOk_memberT]
  have hw := hWrite (Fs.child cD.dd go!"member") R jm DFrac.discard (.except [go!"snap"])
    (1 : Qp).half (1 : Qp).half q h (fun h => ghostVar g.γv (1 : Qp).half (BornPh.running none (some (jm, h)) u r false owner))
    hlen (by simp [Fs.NameSet.Mem]) (Qp.half_add_half 1)
  wp_apply hw $$ [Hq Hh Hv Ht] as %err ⟨#He, -, Hq, %h', Hh, Hv, Ht, -⟩
  · iframe Hq Hh Hv Ht
    iframe #
  iintro Hnc
  ihave Hq := Fs.osCallPerm_congr q (hkey go!"member") $$ Hq
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_close (owner := owner) cD sameImage L g γd γf (lb L γf) jm h' R q $$ [Hrep Hv Hh Ht Hq] with ⟨Hrep, Hv⟩
  · iframe Hrep Hv HpR Hh Ht Hq
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hdf He Hmem Hrd Hnz HclB Hlb Hsn
  iexists g, u, r
  iframe Hs Hv Hrh
  ipureintro; exact hx

theorem restartPreH_memberWritable (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg) :
    ∀ ρ γA, dataR.memberWritable.spec (hG := ⟨G, atCtx L⟩)
      { (restartDMBSel (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L)
        with Qd := memberSelectedRestartQdDf c d bl i a L ρ γA } cfg :=
  restartPreH_memberWritableErr c d bl i (fmtErrorOk (hG := ⟨G, atCtx L⟩)) a L cfg hc
    (by intros; exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable (hG := ⟨G, atCtx L⟩))

/-- I-S. Snapshot directory handle at `restartDMBSel`. -/
theorem restartPreH_snapDir (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let DM := restartDMBSel (memberDataNU c d bl i) (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L
    ∀ (ρ : GName) (γA : ApplyNames) (γd γf : GName) (γB : backend.BNames) (j : Fs.Ino) (D : backend.Data),
      memberSelectedRestartQdDf c d bl i a L ρ γA γd γf γB j D ⊢
        memberSelectedRestartQdDf c d bl i a L ρ γA γd γf γB j D ∗
        ∃ γs : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γs⌝ ∗
          snapDirInvL (config.snapDirOf cfg.DataDir') γs (srvImageM { c.γ with reg := r }) (DM.Rm γd γf) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro DM ρ γA γd γf γB j D
  simp only [memberSelectedRestartQdDf, selectedRestartQdDf, selectedRestartQd, DM, restartDMBSel]
  have hsd : config.snapDirOf (memberDataNU c d bl i).dd = config.snapDirOf cfg.DataDir' :=
    congrArg config.snapDirOf hc.1.symm
  rw [← hsd]
  iintro ⟨Hdf, Hc, Hrd, Hnz, HclB, #Hlb, #Hsd⟩
  iframe Hdf Hc Hrd Hnz HclB Hlb Hsd
  iexists (memberDataNU c d bl i).γsd
  isplitr; · ipureintro; exact hloc
  iExactEq Hsd; rfl

/-- `restartHypsPreH_member` for any predicate of the error (p2-su-err). -/
theorem restartHypsPreH_memberErr (Ew : GoInterface → IProp etcdDistGF) [hPE : ∀ e, Persistent (Ew e)] (Er : GoInterface → IProp etcdDistGF) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    [hA : ErrAny (hG := ⟨G, atCtx L⟩) Er]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hbl : 0 < c.γ.cl.bootLen)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd)
    (hT : fileutil.TouchDirAll.specErr Ew (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hWrite : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr Ew (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS etcdDistGF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) walSrvMr)
    (hVal : schema.Validate.specErr Er (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let C := memberDataNU c d bl i
    let DMs := fun L' : GooseLocalGS etcdDistGF =>
      restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L'
    let γ := { c.γ with reg := r }
    let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
    let WOc := catchUpRecord Cw
    let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
    RestartHypsPreHErr Ew Er R W (DMs L) WOc CU cfg γ (memberIdD d i) (memberSelectedRestartQdDf c d bl i a L) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro R W C DMs γ Cw WOc CU
  obtain ⟨M, hTouchM, hSnap⟩ := restart_data_prefixErr c d bl i a L cfg Ew hc hT true
  let S := fun (γd γf : GName) => iprop(∃ (g : DataGB) (ss : Loc),
    dataStoreB C (image c d bl) sameImage L g γd γf (codeLbStar c d i (pinInputs a) L γf) ∗ □ bootClosed g.γb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
    (∃ p : Option Nat × Option backend.Data, ghostVar g.γpv (1 : Qp).half p) ∗ runPermitB γf ∗ snapHB C L g ss)
  have hBoot := restart_backend_RtWiredErr c d bl i Er a L cfg r ht hb hc hso hVSE hVal
  exact
    ⟨restart_wal_exist c d bl i (pinInputs a) L cfg hc,
     restart_wal_unsaved c d bl i (pinInputs a) L cfg hc,
     restart_wal_dirW c d bl i (pinInputs a) L cfg hc,
     restart_wal_open c d bl i (pinInputs a) L cfg hc,
     restart_toC c d bl i L cfg (pinInputs a) rfl,
     restart_rows c d bl i L cfg hbl,
     ⟨M, S, restart_touchErr c d bl i a L cfg Ew hc hT M hTouchM, hSnap, hBoot⟩,
     restartPreH_memberWritableErr c d bl i Ew a L cfg hc hWrite,
     restartPreH_snapDir c d bl i a L cfg r hc hloc⟩

/-- Connect the concrete guarded restart opener to the bootstrap walk. -/
theorem restartHypsPreH_member (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (r : GName)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hso : storage.snapOpensOk)
    (hbl : 0 < c.γ.cl.bootLen)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let C := memberDataNU c d bl i
    let DMs := fun L' : GooseLocalGS etcdDistGF =>
      restartDMBSel C (image c d bl) sameImage (codeLbStar c d i (pinInputs a)) c.γ L'
    let γ := { c.γ with reg := r }
    let Cw := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
    let WOc := catchUpRecord Cw
    let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ γ.cl.bootLen ≤ (walLastRead w).commit
    RestartHypsPreH R W (DMs L) WOc CU cfg γ (memberIdD d i) (memberSelectedRestartQdDf c d bl i a L) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro R W C DMs γ Cw WOc CU
  have h : RestartHypsPreHErr (fmtErrorOk (hG := ⟨G, atCtx L⟩)) errNe R W (DMs L) WOc CU cfg γ (memberIdD d i) (memberSelectedRestartQdDf c d bl i a L) :=
    restartHypsPreH_memberErr c d bl i (fmtErrorOk (hG := ⟨G, atCtx L⟩)) errNe a L cfg r ht hb hc hso hbl hloc
    (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)))
    (by intros; exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable (hG := ⟨G, atCtx L⟩))
    (by intros; exact wal.ValidSnapshotEntries.specErr_errNe (hG := ⟨G, atCtx L⟩) (srvWalVSE_linked (hG := ⟨G, atCtx L⟩)))
    (schema.Validate.specErr_errNe (hG := ⟨G, atCtx L⟩) (schema.wp_Validate (hG := ⟨G, atCtx L⟩)))
  exact ⟨h.wExist, h.wUnsaved, h.wDirW, h.wOpen, h.wToC, h.wRows, h.dDirs, h.dProbe, h.dSnapDir⟩
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
