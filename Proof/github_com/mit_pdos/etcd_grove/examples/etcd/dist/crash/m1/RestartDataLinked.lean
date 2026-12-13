/- I-F/I-S. Restart operations at the same lower bound as the member's WAL open. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDataProbe
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch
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

/-- I-W. Both ways to witness the restart floor are timeless. -/
theorem restartLb_timeless (γf : GName) (j : Nat) :
    Timeless ((pinInputs a).lb L γf j) := by
  simp only [pinInputs, walLbF, rnCommitLb]
  infer_instance

/-- I-F. The initial data-directory probe uses the same code view that D61 receives. -/
theorem restart_touchData (hc : (member c d bl i (pinInputs a)).cfgOk cfg) (γd γf : GName) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        (member c d bl i (pinInputs a)).CodeD (atCtx L) γd γf }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err; (member c d bl i (pinInputs a)).CodeD (atCtx L) γd γf ∗
        ((⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ ⌜err = GoInterface.nil⌝) }} := by
  letI : ∀ j, Timeless ((pinInputs a).lb L γf j) := restartLb_timeless a L γf
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have heq : (member c d bl i (pinInputs a)).CodeD (atCtx L) γd γf =
      CodeDBc (memberDataNU c d bl i) (image c d bl) sameImage L γd γf ((pinInputs a).lb L γf) := rfl
  rw [heq]
  -- (ledger "The restart's code handle carries `bootClosed`") `CodeDB` lent out of `CodeDBc` and back
  iintro %Φ ⟨#Hpkg, #Hz, Hc⟩ HΦ
  icases CodeDBc_split (memberDataNU c d bl i) (image c d bl) sameImage L γd γf ((pinInputs a).lb L γf) $$ Hc
    with ⟨Hc, Hback⟩
  wp_apply (dataBornTouchData_wp L (G := G)
    (walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)))
    (memberDataNU c d bl i) (image c d bl) sameImage γd γf ((pinInputs a).lb L γf) cfg hc.1.symm) $$ [Hc]
    as %err ⟨Hc, Herr⟩
  · iframe Hpkg Hz Hc
  iapply HΦ
  iframe Herr
  iapply Hback $$ Hc

/-- I-F. The post-open probe at the concrete member and the WAL generation chosen by W33. -/
theorem restart_memberWritable (hc : (member c d bl i (pinInputs a)).cfgOk cfg) :
    dataR.memberWritable.spec (hG := ⟨G, atCtx L⟩)
      (restartDMB (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ L) cfg := by
  letI : ∀ γf j, Timeless ((pinInputs a).lb L γf j) := restartLb_timeless a L
  exact restartDMB_memberWritable L (G := G)
    (walfs.go_etcd_io.etcd.client.pkg.v3.fileutil.wp_IsDirWriteable (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF)))
    (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ cfg hc.1.symm

/-- I-S. The directory handle is at the same member for each new in-memory storage registry. -/
theorem restart_snapDir (hc : (member c d bl i (pinInputs a)).cfgOk cfg) (r : GName)
    (hloc : c.γ.snapLoc (memberIdD d i) = some (memberDataNU c d bl i).γsd) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let DM := restartDMB (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ L
    ∀ (γd γf : GName) (γB : backend.BNames) (j : Fs.Ino) (D : backend.Data),
      DM.Qd γd γf γB j D ⊢ DM.Qd γd γf γB j D ∗
        ∃ γs : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γs⌝ ∗
          snapDirInvH (config.snapDirOf cfg.DataDir') γs (srvImageM { c.γ with reg := r }) (DM.Rm γd γf) :=
  restartDMB_snapDir (memberDataNU c d bl i) (image c d bl) sameImage (pinInputs a).lb c.γ L
    (config.snapDirOf cfg.DataDir') (image c d bl L) (fun γs => c.γ.snapLoc (memberIdD d i) = some γs)
    (congrArg config.snapDirOf hc.1.symm) rfl hloc

/-- I-F. On the first probe the store gives its handle back on either
outcome. On success the walk passes it into the member probe, whose own
success certifies the member path. Both errors end the walk. -/
theorem restart_touch (hc : (member c d bl i (pinInputs a)).cfgOk cfg)
    (M : GName → GName → IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let R := member c d bl i (pinInputs a)
    (∀ (γd γf : GName),
      {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
          R.CodeD (atCtx L) γd γf }}
        (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
          (Val #(path.joinModel [cfg.DataDir', go!"member"])))
      {{ (err : GoInterface), RET #err;
          (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) ∨ (⌜err = GoInterface.nil⌝ ∗ M γd γf) }}) →
    dataR.touchDir.spec R cfg M := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only
  intro hM γd γf sel
  cases sel with
  | member => exact hM γd γf
  | data =>
    simp only [DataDirSel.path, DataDirSel.ready]
    iintro %Φ H HΦ
    wp_apply (restart_touchData c d bl i a L cfg hc γd γf) $$ [H] as %err ⟨HD, Herr⟩
    · iexact H
    iapply HΦ
    icases Herr with (Herr | %he)
    · ileft; iexact Herr
    iright; isplitr
    · ipureintro; exact he
    iExactEq HD; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
