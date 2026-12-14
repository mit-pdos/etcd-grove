/- I-W, I-F, I-B. Restart operations for the deployed member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartToCLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDataLinked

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


/-- I-W, I-S, I-F, I-B. At the member's pinned generation the restart
has the WAL operations, both catch-up transitions and the probes needed
by the walk. The two directory handles connect the data-store calls. -/
theorem restart_hyps (a : Inputs) (r : GName)
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (hb : 0 < c.γ.cl.bootLen)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    let W := seamWI c d bl i L cfg
    let DM := seamDM c d bl i L
    let γ := { c.γ with reg := r }
    let C := catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)
    let CU := fun (w : WalAbs) (j : w64) => catchUpCommitGe w (uint.nat j) ∧ c.γ.cl.bootLen ≤ (walLastRead w).commit
    (∃ (M S : GName → GName → IProp etcdDistGF),
      (∀ (γd γf : GName),
        {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
            R.CodeD (atCtx L) γd γf }}
          (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
            (Val #(path.joinModel [cfg.DataDir', go!"member"])))
        {{ (err : GoInterface), RET #err;
            (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ (⌜err = GoInterface.nil⌝ ∗ M γd γf) }}) ∧
      -- (I-R; D67 lead 12) at the deployment's meta-read mode `!au = true`
      dataR.bootstrapSnapshot.spec cfg M S ∧ dataR.bootstrapBackend.spec R W DM cfg γ S true) →
    RestartHyps R W DM (catchUpRecord C) CU cfg γ (memberIdD d i) true := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only
  rintro ⟨M, S, hTouch, hSnap, hBoot⟩
  exact ⟨restart_wal_exist c d bl i (pinInputs a) L cfg hc,
    restart_wal_unsaved c d bl i (pinInputs a) L cfg hc,
    restart_wal_dirW c d bl i (pinInputs a) L cfg hWE hc,
    restart_wal_open c d bl i (pinInputs a) L cfg hc,
    restart_toC c d bl i L cfg (pinInputs a) rfl, restart_rows c d bl i L cfg hb,
    ⟨M, S, restart_touch c d bl i a L cfg hc M hTouch, hSnap, hBoot⟩,
    restart_memberWritable c d bl i a L cfg hc, restart_snapDir c d bl i a L cfg hc r hloc⟩

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
