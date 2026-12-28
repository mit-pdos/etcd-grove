/- A registered Maintenance receiver at ServeAt and the HashKV entry
of its live member. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintRegistered
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.ServeAt
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.ServeFromStart
public import Proof.net.ListenProto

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
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

theorem wp_Server_maintenance [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [ThreadBoundLe GF (2 ^ 30)] :
    v3rpc.Server.withMaintenance (GF := GF) (fun _ _ => iprop(True)) maintenanceAt :=
  v3rpc.wp_Server_withMaintenance _ _ (constructMaintenance_of_hash v3rpc.wp_NewMaintenanceServer_hash)

theorem wp_ServeAt_maintenance [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt netExt] [ExtSemantics netExt] [HasExt reflectExt]
    [github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
    [go_etcd_io.etcd.client.v3.Assumptions] [_root_.Perennial.net.Assumptions] :
    etcdstart.Serve.specAtWith (GF := GF) maintenanceAt :=
  etcdstart.Serve.wp_proofAtWith _ etcdstart.grpc.wp_KeepaliveEnforcementPolicy
    (fun [_] => wp_Server_maintenance)
    (net.Listen.wp_proofProto _root_.Perennial.net.Listen.wp_proof) etcdstart.grpc.Server.wp_Serve
    client.grpcCfgOk_of_startedM_law_holds client.raftKV_serverM_law_holds

/-- Use the actual Server configuration and the fields preserved at
ServeAt. This entry has no abstract hash-agreement or guarded-call premise. -/
theorem hashKV_served_at [HasExt reflectExt] [ErrorStringLeaf]
    (γ : ServerRaftNames) (γk : KVNames) (ρ : ReqNames) (hm : v3rpc.memberOf γ γk ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true) (s pm : Loc) (C : v3rpc.GrpcCfg GF)
    (E : apply.AEnv GF) (wl : Option KVWl)
    (hA : C.A = v3rpc.srvKVAnsM ρ.kv.au s E ρ ρ.rd wl (W64 0) [] .none 0 none)
    (hE : C.E = E) (il im iu : GoFunc) (sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface)) (q pw ql pc pa : Loc)
    (hregs : v3rpc.serverRegsOk q pw ql pc pa pm regs sregs) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ maintenanceAt s C pm ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk il (srvLgReader s) Q) ∗
      (□ ∀ Q : GoInterface → IProp GF, srvInterceptorOk im iprop(True) Q) ∗
      srvInterceptorOk iu (levelTok 0) v3rpc.learnerReqOk ∗
      srvRevokeBuilt s E ∗ srvRunPool s E ρ.rd ⊢
    grpcServesEnt [il, im, iu] sics regs sregs go!"/etcdserverpb.Maintenance/HashKV"
      (.unary ⟨hashKVReqWire, hashKVRespWire, hashWireSpec γ γk, false⟩) := by
  subst E
  have hrev : C.A.revR = revRd C.E.γ true := by rw [hA]; exact v3rpc.srvKVAnsM_revR ..
  iintro ⟨#Hp, #Hreq, #Hread, #Hm, #Hil, #Him, #Hiu, #Hb, #Hr⟩
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hh := hashHandler_of_registered v3rpc.maintenanceServer.wp_HashKV
    v3rpc.authMaintenanceServer.wp_HashKV persistent.law_holds γ γk ρ hm hc s pm C hrev $$
    [$Hp $Hreq $Hread $Hm]
  ispecialize Hil $$ %v3rpc.learnerReqOk
  ispecialize Him $$ %v3rpc.learnerReqOk
  iapply hashKV_served γ γk ρ.rd C.A C.E hrev s pm il im iu sics regs sregs q pw ql pc pa hregs HL
  iframe #

end Perennial.EtcdGrove.CorruptionCheck

end
