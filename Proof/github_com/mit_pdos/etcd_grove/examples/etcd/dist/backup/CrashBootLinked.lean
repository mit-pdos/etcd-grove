/- Connect backup's client resources to the ordinary crash boot rule. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.DeploymentBootLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open go_etcd_io.raft.v3 Robustness etcdstart
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Net Fs restore Sha256Stream
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open github_com.mit_pdos.etcd_grove.examples.lib.remote

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet
  etcdFsSemStall etcdFsSemOk GooseGlobalGS.gooseInvGS

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
variable [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions]
variable [cl_sem : client.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions]

/-- Boot the ordinary machine list from the member crash proofs, the
conditional snapshot registration and the existing workload shares. -/
theorem etcdBootC_of_backupShares
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (d : Deployment) (Hd : d.WellFormed)
    (σs σc σn : List state) (Hp : BootPremises d σs σc σn) (Hfips : crypto.fips140.GodebugFips140Off)
    (hdisk : BackupDiskStart d σc) (kf : w64 → Option GName) (c : ClusterNames)
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]
      [ρ : github_com.mit_pdos.etcd_grove.examples.lib.remote.RemoteGS]
      (boot : List LogEntry) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
    (∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
      env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
      Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
        (serverProg d i) env (Pc i)) →
    ⊢ backupCalls (G := G) kf c d -∗
      ([∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) -∗
      ([∗list] j ↦ _w ∈ d.workloads, startShares (Gg := G) (ρ := ρ) d boot (d.members.length + j)) -∗
      ([∗list] n ↦ _x ∈ d.nodeList,
        startShares (Gg := G) (ρ := ρ) d boot (d.members.length + d.workloads.length + n)) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
  intro G π ρ boot Pc Hwp
  obtain ⟨_, _, _, _, hc, _⟩ := id Hp
  iintro Ha Hfirst HO HN
  ihave Hclients := orchWithBackup_start ρ kf c d Hd boot $$ [$Ha $HO]
  iapply (etcdBootC_of_shares d Hd σs σc σn Hp Hfips Hmux boot Pc Hwp
    (orchWithBackup ρ kf c d)
    (fun j _ hi σ hσ hbl => orchBootAt hconn hread d Hd Hfips σc hc.2 hdisk j hi σ hσ hbl ρ kf c))
    $$ Hfirst Hclients HN

end Perennial.EtcdGrove.etcd_dist
end
