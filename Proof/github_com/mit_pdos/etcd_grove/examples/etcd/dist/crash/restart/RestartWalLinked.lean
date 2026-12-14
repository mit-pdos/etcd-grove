/- I-W/I-F. The closed WAL probes frame the allocation and handoff evidence. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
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

variable (a : Inputs) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-W, I-F. WAL existence at an image. -/
theorem restart_wal_exist
    (hc : (member c d bl i a).cfgOk cfg) :
    walR.Exist.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γf
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  wp_apply (walKeepR_exist (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L))
      (by intros; exact walfs.wal.wp_Exist walCodec walSrvMr)
      (memberWalLoc (memberNameD d i)) cfg.DedicatedWALDir' hc.2 γw
      (memberClD c d bl).γ.cl (memberIdD d i) sd n) $$ [Hc] as %b ⟨%h, Hc⟩
  · iframe Hc
  iapply HΦ
  isplitr
  · ipureintro; exact h
  iunfold codeW
  isimp only [memberClD, memberClOf]
  iframe Hrest
  iexists n
  iexact Hc

/-- I-W, I-F. A saved image takes the restart arm. -/
theorem restart_wal_unsaved
    (hc : (member c d bl i a).cfgOk cfg) :
    walR.Unsaved.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γf
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro %Φ ⟨#Hpkg, #Hlg, Hc⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  wp_apply (walKeepR_unsaved (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L))
      (by intros; exact walfs.wal.wp_Unsaved walSrvMr walSrvU walSrvU_ok walSrvU_snapCoh wal_decEnvSupply)
      (memberWalLoc (memberNameD d i)) cfg.DedicatedWALDir' hc.2 cfg.Logger' γw
      (memberClD c d bl).γ.cl (memberIdD d i) sd n) $$ [Hc] as %b %err ⟨%h, Hc⟩
  · iframe Hlg Hc
  iapply HΦ
  isplitr
  · ipureintro; simp [h]
  iunfold codeW
  isimp only [memberClD, memberClOf]
  iframe Hrest
  iexists n
  iexact Hc

/-- I-W, I-F. The WAL directory probe discharges the no-error branch. -/
theorem restart_wal_dirW
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hc : (member c d bl i a).cfgOk cfg) :
    walR.dirW.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γf
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  ihave ⟨%area, Hc⟩ : ∃ area : WalA etcdDistGF, walCodeRC (memberWalLoc (memberNameD d i)) γw (memberClD c d bl).γ.cl (memberIdD d i) sd ((memberClD c d bl).γ.snapLoc (memberIdD d i)) (qfM c d bl i (atCtx L)) n $$ [Hc]
  · iunfold walCodeRC at Hc
    icases Hc with ⟨%area, Hc⟩
    iexists area
    iunfold walCodeRC
    iexists area
    iexact Hc
  letI := area.W
  wp_apply (walKeepR_dirW (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L))
      (by intros; exact walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteableNET (hWE L))
      (memberWalLoc (memberNameD d i)) cfg.DedicatedWALDir' hc.2 γw
      (memberClD c d bl).γ.cl (memberIdD d i) sd n) $$ [Hc] as %err ⟨%h, Hc⟩
  · iframe Hc
  iapply HΦ
  isplitr
  · ipureintro; exact h
  iunfold codeW
  isimp only [memberClD, memberClOf]
  iframe Hrest
  iexists n
  iexact Hc

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
