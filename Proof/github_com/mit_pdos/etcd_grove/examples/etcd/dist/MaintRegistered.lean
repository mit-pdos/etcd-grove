/- The Maintenance constructor evidence on the receiver that the
registration table actually uses. These fields are shared by methods. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintHashDispatch
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Server
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProofMode Net EtcdPb etcd_dist mvcc.api
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

def maintenanceAt (s : Loc) (C : v3rpc.GrpcCfg GF) (pm : Loc) : IProp GF :=
  iprop(∃ (ms aa : Loc) (hs hn : GoInterface) (cid mid : w64),
    v3rpc.amsIs pm ms aa ∗ ⌜aa ≠ null⌝ ∗
    structFieldRef v3rpc.AuthAdmin go!"ag" aa ↦□
      (interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface) ∗
    structFieldRef v3rpc.maintenanceServer go!"hasher" ms ↦□ hs ∗
    hashStoreAnswer C.E.γ hs ∗
    v3rpc.hdrIs (structFieldRef v3rpc.maintenanceServer go!"hdr" ms) s C.A cid mid ∗
    v3rpc.maintFields ms s hn ∗ v3rpc.healthNotifierIs hn ∗
    -- (d4-status-srv, 2026-12-21) the fields `Status` reads, its version adapter
    ∃ va : Loc, v3rpc.maintStatusFields ms s va)

instance maintenanceAt_persistent (s : Loc) (C : v3rpc.GrpcCfg GF) (pm : Loc) :
    Persistent (maintenanceAt s C pm) := by
  unfold maintenanceAt; infer_instance

theorem constructMaintenance_of_hash (hnew : v3rpc.NewMaintenanceServer.hashSpec (GF := GF)) :
    v3rpc.Server.constructMaintenance (GF := GF) (fun _ _ => iprop(True)) maintenanceAt := by
  intro s C hn
  iintro %Φ ⟨#Hp, #Ha, #Hl, #Hw, #Hmv, #Hlog, #Hn, -⟩ HΦ
  iapply (hnew s C.A C.lg0 C.wsl hn C.E.γ) $$ []
  · iframe #
  inext
  iintro %v ⟨%p, %ms, %aa, %hs, %cid, %mid, %hv, #Hams, %haa, #Hag, #Hhs, #Hstore, #Hhdr, #Hf, #Hsf⟩
  iapply HΦ
  iexists p
  iunfold maintenanceAt
  isplitr
  · ipureintro; exact hv
  iexists ms, aa, hs, hn, cid, mid
  iframe #
  ipureintro; exact haa

/-- The reader's view contains the store invariant with the exact log
and compaction predicates, in either auth mode. -/
theorem hashStore_of_serverRead (on : Bool) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (hc : apply.chainCompacts γr.kv.ch0 = true) :
    isServerReadM on s E γr ⊢ hashStoreInv E.kv E.γ γr E.γs := by
  iintro #Hr
  iunfold isServerReadM at Hr
  icases Hr with ⟨%v, #Hf⟩
  iunfold srvReadFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hki, -⟩
  iunfold srvKVInvsU at Hki
  icases Hki with ⟨Hki, -⟩
  iunfold srvKVInvs at Hki
  icases Hki with ⟨-, -, -, -, #Hstore, %hcp, %hnx, -⟩
  unfold hashStoreInv
  isplitr
  · rw [srvApi.kvStoreInv_eq, show srvApi.kvNx (GF := GF) γr = E.Nx from hnx.symm,
      show srvApi.crevOk (GF := GF) γr = E.Cp from hcp.2.symm]
    iexact Hstore
  ipureintro; exact hc

/-- Obtain both the guard's auth fields and the hash method's exact
read from the views already supplied to the running server. -/
theorem hashHandler_of_registered [ErrorStringLeaf]
    (hin : v3rpc.maintenanceServer.HashKV.spec (GF := GF))
    (hauth : v3rpc.authMaintenanceServer.HashKV.spec (GF := GF))
    (hp : persistent.law (GF := GF)) (γ : ServerRaftNames) (γk : KVNames)
    (ρ : ReqNames) (hm : v3rpc.memberOf γ γk ρ.rd)
    (hc : apply.chainCompacts ρ.rd.kv.ch0 = true)
    (s pm : Loc) (C : v3rpc.GrpcCfg GF) (hrev : C.A.revR = mvccReaders C.E.γ 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isServerReqM ρ.kv.au s C.E ρ ∗ isServerReadM ρ.kv.au s C.E ρ.rd ∗
      maintenanceAt s C pm ⊢ hashHandler γ γk C.A C.E pm := by
  iintro ⟨#Hp, #Hreq, #Hread, #Hm⟩
  ihave #Ha := srvAuthAt_of_viewsM _ s C.E ρ ρ.rd $$ [$Hreq $Hread]
  ihave Hinv := hashStore_of_serverRead _ s C.E ρ.rd hc $$ Hread
  iunfold maintenanceAt at Hm
  icases Hm with ⟨%ms, %aa, %hs, %hn, %cid, %mid, #Hams, %haa, #Hag, #Hhs, #Hstore, #Hhdr, -⟩
  ihave #Hmethod := hashKVMethod_of_store hp γ γk ρ.rd hm C.E.kv C.E.γ C.E.γs hs $$ [$Hinv $Hstore]
  iapply hashHandler_of_method hin hauth γ γk C.A C.E.γ hrev C.E pm ms aa s hs cid mid
  iunfold v3rpc.authAdminIs
  iframe #
  ipureintro; exact haa

end Perennial.EtcdGrove.CorruptionCheck

end
