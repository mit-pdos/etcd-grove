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
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, seamWI, codeW]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
<<<<<<< HEAD
  iintro %Φ ⟨#Hpkg, #Hzap, Hsnap, ⟨Hc, Hpend, %Hs, %S, %γb, %xc, #Hhist, Hnz, #Himg, #Hbind, -, #Hconvert, -, ⟨%g, #Hsd⟩, -⟩, #Hor, -⟩ HΦ
  wp_apply (walKeepR_open (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
=======
  iintro %Φ ⟨#Hpkg, #Hzap, Hsnap, ⟨Hc, Hpend, %Hs, %S, %γb, %xc, #Hhist, Hnz, #Himg, #Hbind, -, -, #Hconvert, -,
    ⟨%g, #Hsd⟩, ⟨%γm, #Hnm⟩, -⟩, #Hor, Hnr⟩ HΦ
  -- (I-S, I-W; ledger "T3 restart consumer", WAL lead 81) the non-return arm: the witness `NRB` at the boot pin is the
  -- member's torn flag's lower bound (`member_nrLb`), which with the store's names of the flag (`codeW`'s `tornNmR`) is
  -- `walKeepR_open`'s `nr` premise; the open refutes it (`⌜nr = false⌝`: the store holds the mint permit while the flag
  -- is set, and a returning `ReadAll` takes the permit)
  ihave Hnr : (if nr then iprop(∃ γT γm : GName, tornNmR γw γT γm ∗ monoNatLbOwn γT 1) else iprop(True)) $$ [Hnr]
  · cases nr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; trivial
    · simp only [↓reduceIte] at *
      iunfold ImgR.NRB at Hnr
      icases Hnr with ⟨%w0, -, Hn⟩
      iexists (c.tornF (memberIdD d i)), γm
      iframe Hnm
      iapply member_nrLb c d bl i a (atCtx L) w0
      iExactEq Hn; rfl
  -- (WAL lead 85) the open reads only the saved torn fact of the restart's torn result
  ihave #Hor' : iprop(□ (newestRR γw (snapPairOf (so.map SnapC.model)) ∨ tornRR γw)) $$ []
  · imodintro
    icases Hor with (#H | #H)
    · ileft; iexact H
    · iright; iunfold tornLbR at H; icases H with ⟨#H, -⟩; iexact H
  wp_apply (walKeepR_open (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L)) config.ServerConfig.wp_WALDir zap.Logger.wp_Fatal zap.Logger.wp_Info zap.wp_Error
>>>>>>> a928023f28e
      raftpb.SnapshotMetadata.wp_GetIndexCC raftpb.SnapshotMetadata.wp_GetTermCC srvWalOpen_linked
      srvWalReadAll_linked srvWalClose_linked srvWalRepair_linked srvWalRepairHeld_linked srvWalDrop_linked
      wp_unmarshalWALMetadata bootstrap.walHandleStepK.law_holds (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (memberIdD d i) sd cfg hc.2.symm γw sp dq so hnf nr)
    $$ [Hsnap Hc Hnr] as %w %hp %esl %sp' %mp ⟨%hsp, %hnr0, Hsnap, %md, HW, Hrd⟩
  · iframe Hzap Hsnap Hor' Hnr
    iunfold walCodeR
    iexact Hc
  iapply HΦ
  iframe Hsnap
  isplitr
  · ipureintro; exact hsp
  isplitr
  · ipureintro; exact hnr0
  iexists md
  iframe Hrd
  iexists γf, g, γb, xc, Hs, S
  iframe Hsd Hbind Hconvert Hhist Hnz Himg Hpend HW

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
