/- A stable client starts from empty package state on its own work disk. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.BootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.ClientLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExtsCrash
@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Fs Robustness Net restore
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Sha256Stream
attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  etcdFsSemOk

/-- Start backup.Run on the fresh disk against the registered one-voter,
auth-off service with explicit checksum bindings. This is a client step
only. It gives no guarantee of freshness or of successful completion. -/
theorem backupClientBoot [GoGlobalContext] [lctx : GoLocalContext] [go.Semantics] [_root_.Perennial.errors.Assumptions]
    [github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions] [backup.Assumptions]
    [FuncUnfold _root_.Perennial.crypto.sha256.New [] newImpl]
    [MethodUnfold receiver go!"Write" writeImpl]
    [MethodUnfold receiver go!"Sum" sumImpl]
    (hconn : go.typeSetContains receiver _root_.Perennial.syscall.Conn.ty = false)
    (hread : go.typeSetContains receiver _root_.Perennial.io.ReaderFrom.ty = false)
    (c : ClusterNames) (dep : Deployment) (hd : dep.WellFormed)
    (m : Member) (hm : dep.members[0]? = some m) (hfips : crypto.fips140.GodebugFips140Off)
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] :
    Net.DistBootWpSLT etcdThreads 0 etcdSteps
      (App (Val backup.initialize') (Val #()) ;;
        (App (App (Val (@! backup.Run)) (Val #m.client)) (Val #go!"/work")) ;; #())
      snapshotClientState
      (snapshotAddrAt (G := G) noFloor c m.client (dep.ids.getD 0 (W64 0)) digest) := by
  obtain ⟨hstart, -, hbl, -⟩ := snapshotClientState_start
  intro hG hGG hL _ hrb hT
  obtain ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩ := hG
  simp only at hGG hL
  subst hGG hL
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G', ⟨fl, lc, nh, gs, th, cr⟩⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [hT]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hrb; omega⟩
  letI := etcdNetExtsCrashInterpD4b
  iintro Haddr Hls Hgs Htok
  imod Net.fsStartResG_of_localStart hG.goose_localGS snapshotClientState.world hstart $$ Hls with ⟨%hE, Hfs⟩
  imodintro
  wp_apply (wp_backupInitialize hfips ((congrFun hE _).trans hbl)) $$ [$Hgs] as #Hpkg
  wp_bind (App (App (Val (@! backup.Run)) _) _)
  ihave Hrun := wp_backupClient hconn hread c dep hd m hm hfips hG.goose_localGS hE $$
    [$Hpkg $Htok $Hfs $Haddr]
  iapply wp_wand $$ Hrun
  iintro %v ⟨%ok, %hv⟩
  subst v
  wp_auto
  ipureintro; rfl

end Perennial.EtcdGrove.etcd_dist
