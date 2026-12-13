/- I-W/I-F. The WAL open consumes the pinned closed handle and retains the same allocation evidence. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalOpenLinked

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalHandleStepLawHolds
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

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

/-- I-W, I-R. Link opening, repair, synchronized drop and metadata decoding to the W27 handle. -/
theorem restart_wal_open
    (hc : (member c d bl i a).cfgOk cfg) :
    walR.open.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γf sp dq so nr hnf
  -- (I-S; ledger "T3 restart consumer", "The open's flag") the non-return arm: m1's `NR` is `False` until the torn
  -- flag lands (its real proof is `ReadAll` at `Pt := nr = false ∧ newest`), so the arm is refuted before the call
  cases nr
  case true =>
    iintro %Φ ⟨-, -, -, -, -, Hn⟩ -
    simp only [↓reduceIte]
    iunfold ImgR.NRB at Hn
    icases Hn with ⟨%w0, -, HF⟩
    simp only [member, ImgR.ofParts]
    iexfalso; iexact HF
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, seamWI, codeW]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro %Φ ⟨#Hpkg, #Hzap, Hsnap, ⟨Hc, Hpend, %Hs, %S, %γb, %xc, #Hhist, Hnz, #Himg, #Hbind, -, #Hconvert, -, %g, #Hsd⟩, #Hor, -⟩ HΦ
  wp_apply (walKeepR_open (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L)) config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
      raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
      srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
      wp_unmarshalWALMetadata bootstrap.walHandleStepK.law_holds (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (memberIdD d i) sd cfg hc.2.symm γw sp dq so hnf)
    $$ [Hsnap Hc] as %w %hp %esl %sp' %mp ⟨%hsp, Hsnap, %md, HW, Hrd⟩
  · iframe Hzap Hsnap Hor
    iunfold walCodeR
    iexact Hc
  iapply HΦ
  iframe Hsnap
  isplitr
  · ipureintro; exact hsp
  iexists md
  iframe Hrd
  iexists γf, g, γb, xc, Hs, S
  iframe Hsd Hbind Hconvert Hhist Hnz Himg Hpend HW

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
