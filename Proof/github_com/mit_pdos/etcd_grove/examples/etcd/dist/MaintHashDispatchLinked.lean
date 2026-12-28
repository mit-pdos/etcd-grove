/- Link the sampled store, the guarded method and the registered dispatch
to the pinned Maintenance implementation. -/
module

public import Proof.go_etcd_io.etcd.client.v3.MsgCodecLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_HashKV_Handler

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem wp_NewMaintenanceServer_hash_handler [HasExt reflectExt]
    [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [ThreadBoundLe GF (2 ^ 30)]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [ErrorStringLeaf]
    (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (hm : v3rpc.memberOf γ γk γr) (A : v3rpc.KVAns GF) (E : apply.AEnv GF)
    (hrev : A.revR = mvccReaders E.γ 1)
    (γs : srvApi.KVSNames) (s lg0 wsl : Loc) (hn : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        v3rpc.raftKV s A ∗ srvCfgFieldAddr s go!"Logger" ↦□ lg0 ∗
        srvKVAddr s ↦□ v3rpc.wsIface wsl ∗ srvAuthAt s E ∗ zapLoggerOrNil lg0 ∗
        hashStoreInv (v3rpc.wsIface wsl) E.γ γr γs }}
      (App (App (Val (@! v3rpc.NewMaintenanceServer)) (Val #s)) (Val #hn))
    {{ (v : GoInterface), RET #v; ∃ p : Loc, ⌜v = hashReceiver p⌝ ∗ hashHandler γ γk A E p }} :=
  new_hash_handler v3rpc.wp_NewMaintenanceServer_hash v3rpc.maintenanceServer.wp_HashKV
    v3rpc.authMaintenanceServer.wp_HashKV persistent.law_holds γ γk γr hm A E hrev γs s lg0 wsl hn

/-- The entry used by etcdMaintSvc at the server's registered receiver.
The log interceptor and metrics interceptor lend their resources to the
same chain as the unary learner check. -/
theorem hashKV_served (γ : ServerRaftNames) (γk : KVNames) (γr : ReadNames)
    (A : v3rpc.KVAns GF) (E : apply.AEnv GF) (hrev : A.revR = mvccReaders E.γ 1)
    (s p : Loc) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      hashHandler γ γk A E p ∗ srvInterceptorOk il (srvLgReader s) v3rpc.learnerReqOk ∗
      srvInterceptorOk im iprop(True) v3rpc.learnerReqOk ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/HashKV"
      (.unary ⟨hashKVReqWire, hashKVRespWire, hashWireSpec γ γk, false⟩) :=
  (hashRun_of_handler etcdserverpb._Maintenance_HashKV_Handler.wp_proof
    γ γk γr A E hrev s p il im iu HL).trans
    (hashServed_of_run γ γk p _ sics regs sregs q pw ql pc pa hregs
      pbHashKVRequestT_ok pbHashKVResponseT_ok)

end Perennial.EtcdGrove.CorruptionCheck

end
