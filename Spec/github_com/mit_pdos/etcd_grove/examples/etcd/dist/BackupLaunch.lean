/- The optional two stable clients of dist.StartWithBackup. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ReadLaunch
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotDisk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentLit
public import Proof.crypto.sha256.Streaming

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Sha256Stream

attribute [local instance] etcdNetExts

/-- Exactly the guard in dist.backupEligible. PutGet has no separate nodes. -/
def backupEligible (d : Deployment) : Prop :=
  d.members.length = 1 ∧ d.cfg.auth = false ∧ d.workloads.map Workload.kind = [W64 4] ∧ d.WellFormed

/-- The additional Go package and table entries used only by backup.
The streaming receiver implements neither syscall.Conn nor io.ReaderFrom. -/
structure BackupBindings [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] : Prop where
  pkg : backup.Assumptions
  new : FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl
  write : MethodUnfold receiver go!"Write" writeImpl
  sum : MethodUnfold receiver go!"Sum" sumImpl
  conn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false
  readerFrom : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false

def backupMachine [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] (m : Member) : Expr × state :=
  ((App (Val backup.initialize') (Val #()) ;;
    (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #go!"/work")) ;; #()), snapshotClientState)

def backupWriter [GoGlobalContext] [GoSemanticsFunctions] (d : Deployment) : Expr :=
  client.initialize' #() ;;
  App (Val (@! client.RunPutGet)) (nodesLitE (d.members.map Member.client)) ;; #()

open Classical in
/-- A separate process for each client, in the order used by dist.runBackupClients.
The ordinary and read proxy plans are unchanged when backup is off or ineligible. -/
def stablePrograms [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
    (d : Deployment) (σc σn : List state) (plan : Option readlaunch.Plan) (useBackup : Bool) :
    List (Expr × state) :=
  if useBackup = true ∧ backupEligible d then
    (d.members.zip σc).flatMap fun (m, σ) => [(backupWriter d, σ), backupMachine m]
  else readlaunch.programs d σc σn plan

end Perennial.EtcdGrove.etcd_dist
