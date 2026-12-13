/- I-W, I-CU. Close leaves the WAL history in the same owner through recovery. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartCatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.CatchUpC12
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

open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)


/-- I-W. Close reads the current history through the history owner's invariant.
The pending allocation excludes a graceful stop holding the history at the same time. -/
private theorem close_history (h : WalH etcdDistGF) (γs γw : GName)
    (cl : Cluster) (nid : w64) (sd : w64 → IProp etcdDistGF) [∀ x, Timeless (sd x)] :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ storeInvR h.toWalA γw cl nid sd sloc -∗ histGsR γw γs -∗ walHistInvK h γs (walAbsPartK γw h.md) -∗
      allocPendR γw (1 : Qp).half -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        (AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
          <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ allocPendR γw (1 : Qp).half }>) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hmask : (↑walStoreRN : CoPset) ⊆ WalFs.walAuMask ∖ ↑walHistKN := by
    have hd : (↑walStoreRN : CoPset) ## ↑walHistKN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨walStoreRN_sub_walAuMask p hp, fun hn => hd p ⟨hp, hn⟩⟩
  iintro #Hstore #Hgs #Hinv Hp Hnc
  iauintro
  unfold atomic_acc
  iunfold walHistInvK at Hinv
  iinv Hinv with Hi Hclose
  all_goals first | exact walHistKN_sub_walAuMask | skip
  icases Hi with (Hb | Ht)
  rotate_left
  · imod (later_exists_except0 (PROP := IProp etcdDistGF)) $$ Ht with ⟨%Hf, >Ht⟩
    iunfold storeInvR at Hstore
    imod inv_acc hmask $$ Hstore with ⟨Hbody, -⟩
    imod (storeBody_elim h.toWalA γw cl nid sd) $$ Hbody with (Hb | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    icases Hb with ⟨%p, %Hs0, %S, %γsh, %id, %cid, %H, %m, Hb, -, HR⟩
    iunfold storeCoreTR at Hb
    icases Hb with ⟨-, -, #Hgs', -⟩
    icases histGsR_agree γw _ _ $$ Hgs Hgs' with %he
    subst γsh
    iunfold storeRaftRL at HR
    icases HR with (⟨-, Hpre⟩ | ⟨-, #Ha, -⟩)
    · iunfold storePreR at Hpre
      icases Hpre with ⟨-, Hsh, -⟩
      iexfalso; iapply walHistShK_half_full γs H Hf $$ Hsh Ht
    · iexfalso; iapply allocPendR_allocatedR γw _ $$ Hp Ha
  imod (later_exists_except0 (PROP := IProp etcdDistGF)) $$ Hb with ⟨%H, Hb⟩
  imod (later_exists_except0 (PROP := IProp etcdDistGF)) $$ Hb with ⟨%n, Hb⟩
  icases Hb with ⟨>Hr, >Hsh, >Hab⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists H, true
  iframe Hr
  isplit
  all_goals
    iintro Hr
    imod Hmc with -
    imod Hclose $$ [Hr Hsh Hab] with -
    · inext; ileft; iexists H, n; iframe
    imodintro
    iframe Hnc Hp

/-- I-CU. After a synchronized catch-up, close releases the call permission
and the unlocked token. The durable history, floor and pending allocation survive. -/
theorem restart_close :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.close.law (hG := ⟨G, atCtx L⟩) (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw wl md B S σ
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  isimp only [catchUpStore, seamCatch] at Hc
  icases Hc with ⟨%a, %sd0, %sloc0, %Hs, -, -, Hp, Ho, -⟩
  iunfold seamOpen at Ho
  icases Ho with ⟨%h, %H, %m, %hwl, Hown, Hop, Hpur, -⟩
  have hw : h.w = wl := hwl.1
  subst wl
  iunfold seamOwner at Hown
  icases Hown with ⟨%γf, %γs, %g, %γb, %xc, %Hs0, %q, %hf, #Hi, #Hhist, #Hgs, #Hsd, #Hbind,
    #Hinv, #Hlb, Hw, Hpin, #Hkeep, Harea, #Hsy, Hstart⟩
  have hm := seam_synced_end md h.md B H m hf.2.2.2.1 hf.2.1 hf.2.2.2.2.2
  have hlast := hf.2.2.2.2.1
  subst m σ
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by intro x; unfold sd bkImage.srvSnapSd snapSaved; infer_instance
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; letI := h.sat
  iunfold storage.walOpen at Hop
  icases Hop with ⟨Hws, #Hok, -⟩
  iunfold walPurgeRight at Hpur
  have hclose : go_etcd_io.etcd.server.v3.storage.wal.WAL.Close.spec (GF := etcdDistGF) (Sio := h.Sio) walSrvP walSrvMr := srvWalClose_linked h.Sio
  wp_apply (hclose h.R h.jr h.r h.w h.dir (.shared h.γ)
      (fun _ => allocPendR γw (1 : Qp).half)) $$ [Hws Hpur Hp] as %err Hpost
  · iframe Hok
    isplitl [Hws]
    · iexact Hws
    iframe Hpur
    iintro Hnc
    iapply walHistH_closeAUK h (iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ allocPendR γw (1 : Qp).half))
    iapply close_history L h γs γw c.γ.cl (memberIdD d i) sd $$ Hi Hgs Hinv Hp Hnc
  icases Hpost with (⟨%he, %wd, Hp, -, Hu, Hperm⟩ | %hbad)
  · iapply HΦ
    isplitr
    · ipureintro; exact he h.cov
    isimp only [catchUpStore, seamCatch]
    iframe Hp
    iunfold seamClosed
    iexists h, H
    isplitr
    · ipureintro; exact hwl.2
    isplitr [Hu Hperm]
    rotate_left
    · isplitl [Hu]
      · iexact Hu
      iexact Hperm
    iunfold seamOwner
    iexists γf, γs, g, γb, xc, Hs0, q
    iframe Hi Hhist Hgs Hsd Hbind Hinv Hlb Hw Hpin Hkeep Harea Hsy Hstart
    ipureintro; exact hf
  · exact absurd h.cov hbad.2

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
