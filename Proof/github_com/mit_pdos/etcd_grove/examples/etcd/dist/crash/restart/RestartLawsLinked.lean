/- I-CU, I-W. The actual catch-up handle realizes all nine C12 laws. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartSaveLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCloseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartReopenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCatchCalleesLinked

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


/-- I-CU. The code and the invariant use the member's own WAL names.
The handle stays installed through both writes and across close and reopen. -/
theorem restart_catch_laws (a : Inputs) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
    CatchUpLaws (member c d bl i a) (seamWI c d bl i L cfg) C (catchUpRecord C) c.γ.cl cfg := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  exact ⟨split_holds _, made_holds _ _ _, raftView_holds _ _ _, restart_saveRaise c d bl i L cfg a,
    restart_snap c d bl i L cfg a, restart_saveSnap c d bl i L cfg a, restart_sync c d bl i L cfg,
    restart_close c d bl i L cfg, restart_reopen c d bl i L cfg⟩

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
