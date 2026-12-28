/- Register the member's combined service once. The restarted member and
the backup client use the same address, stream completion and digest. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotLinked
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.BootImageLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode Net CorruptionCheck backend.SnapshotPipe
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart leasetiming

variable {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
  [HasExt reflectExt] [GoGlobalContext]

section global
variable [lctx : GoLocalContext] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

namespace SnapshotTable

open EtcdPb go_etcd_io.etcd.api.v3

/- Register only the wire data before any local heap exists. The proof
of snapshotAddrAt_local checks the full table against withSnapshot by
definitional equality, including the response queue and completion. -/
abbrev requestWire : ProtoWire :=
  ⟨etcdserverpb.SnapshotRequest.ty, SnapshotReqC, snapshotReqTree,
    .ofInjective (fun c => Pos.Countable.encode c.uf)
      (fun a b h => by have := Pos.encode_inj h; cases a; cases b; simp_all), some snapshotRequestEnc⟩

abbrev responseWire : ProtoWire :=
  ⟨etcdserverpb.SnapshotResponse.ty, SnapshotRespC, snapshotRespTree, snapshotResponseCountable, some snapshotRepEnc⟩

def deliveryAt (digest : List w8 → List w8) (γ : StreamNames) (i : Nat)
    (c : SnapshotRespC) : IProp GF :=
  letI := snapshotResponseCountable
  iprop(∃ xs : List SnapshotRespC, monoListLbOwn γ.down xs ∗
      ⌜xs.length = i ∧ backend.SnapshotPipe.Progress restore.bootImage digest xs c⌝)

def downloadAt (digest : List w8 → List w8) (xs : List SnapshotRespC) : IProp GF :=
  iprop(∃ cid mid : w64, ⌜endsInTrailer cid mid digest xs⌝ ∗
    ∃ (D : backend.Data) (T : Nat), ⧖ T ∗
      ⌜restore.bootImage D T ∧ RestoreInput D T digest (payload xs)⌝)

def entry (digest : List w8 → List w8) : GrpcSvcEntry GF :=
  .streamEnd ⟨requestWire, responseWire, fun _ _ => iprop(True), fun _ => deliveryAt digest,
    fun _ sg Dn => iprop(⌜Dn = deliveryAt digest sg⌝)⟩ (fun _ => downloadAt digest)

end SnapshotTable

def snapshotSvc (kf : w64 → Option GName) (c : ClusterNames)
    (mid : w64) (digest : List w8 → List w8) : GrpcSvc GF := fun name =>
  etcdSvcMaintW c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk)
    (kvFloorSeen (kf mid)) name <|>
      if name = snapshotPath then some (SnapshotTable.entry digest) else none

/-- One slot map serves the same table at every local heap, including
the heap created by a restart and the one running etcdutl. -/
def snapshotAddrAt (kf : w64 → Option GName) (c : ClusterNames) (a : GoString) (mid : w64)
    (digest : List w8 → List w8) : IProp GF :=
  iprop(∃ σ : NetSlotGS,
    grpcAddrAt (Gg := G) (π := π) (σ := σ) a (snapshotSvc kf c mid digest))

instance snapshotAddrAt_persistent (kf : w64 → Option GName) (c : ClusterNames) (a : GoString)
    (mid : w64) (digest : List w8 → List w8) :
    Persistent (snapshotAddrAt (G := G) kf c a mid digest) := by
  unfold snapshotAddrAt; infer_instance

theorem snapshotAddr_set (E : CoPset) (kf : w64 → Option GName) (c : ClusterNames)
    (a : GoString) (mid : w64) (digest : List w8 → List w8) :
    ⊢ regCtx (Gg := G) -∗ addrUnset (Gg := G) a ={E}=∗ snapshotAddrAt (G := G) kf c a mid digest := by
  iintro #Hr Hu
  imod depSlots_alloc (Gg := G) E with ⟨%σ, #Hs⟩
  imod grpc_addr_set (Gg := G) (σ := σ) E a (snapshotSvc kf c mid digest)
    $$ Hr Hs Hu with #Ha
  imodintro
  iunfold snapshotAddrAt
  iexists σ
  iexact Ha

theorem snapshotClientsAt_start (kf : w64 → Option GName) (digest : List w8 → List w8)
    (c : ClusterNames) (ns : List ClusterMember) :
    ⊢ regCtx (Gg := G) -∗ ([∗list] m ∈ ns, addrUnset (Gg := G) m.client) ={⊤}=∗
      [∗list] m ∈ ns, snapshotAddrAt (G := G) kf c m.client m.id digest := by
  induction ns with
  | nil =>
    iintro - -
    imodintro
    iempintro
  | cons m ns ih =>
    iintro #Hr Hs
    icases BigSepL.bigSepL_cons.1 $$ Hs with ⟨Ha, Hs⟩
    imod (snapshotAddr_set ⊤ kf c m.client m.id digest) $$ Hr Ha with #Hat
    imod ih $$ Hr Hs with #Hcs
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe #

theorem snapshot_addrsSet (d : Deployment) (hnd : d.ids.Nodup)
    (kf : w64 → Option GName) (digest : List w8 → List w8) :
    addrsSet.law (G := G) d (withHealth d kf
      (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest)) :=
  addrsSet_withHealth d hnd kf _ (snapshotClientsAt_start kf digest)

theorem snapshotClientsAt_member (kf : w64 → Option GName) (digest : List w8 → List w8)
    (c : ClusterNames) (d : Deployment) (i : Nat) (m : Member) (hi : d.members[i]? = some m) :
    ([∗list] n ∈ cmsD d, snapshotAddrAt (G := G) kf c n.client n.id digest) ⊢
      snapshotAddrAt kf c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client
        (d.ids.getD i (W64 0)) digest := by
  obtain ⟨hid, hcl⟩ := members_getD_ids d i m hi
  rw [hid, hcl, cmsD_eq, BigSepL.bigSepL_map]
  iintro H
  iapply BigSepL.bigSepL_lookup hi $$ H

end global

section localHeap
variable [hG : HeapGS .hasLC GF] [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions] [π : NetProtoGS]

/-- The address required by both wp_Serve_snapshot_restart and Save.wp_at_server. -/
theorem snapshotAddrAt_local (kf : w64 → Option GName) (c : ClusterNames) (a : GoString)
    (mid : w64) (digest : List w8 → List w8) :
    snapshotAddrAt (G := hG.goose_globalGS) kf c a mid digest ⊢
      ∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a
        (withSnapshot (etcdSvcMaintW c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk)
          (kvFloorSeen (kf mid))) restore.bootImage digest) := by
  iintro Ha
  iunfold snapshotAddrAt at Ha
  icases Ha with ⟨%σ, #Ha⟩
  iexists σ
  iExactEq Ha; rfl

/-- The address and lookup used together in v3Manager.Save.wp_backup. -/
theorem snapshotAddrAt_backup (kf : w64 → Option GName) (c : ClusterNames) (a : GoString)
    (mid : w64) (digest : List w8 → List w8) :
    snapshotAddrAt (G := hG.goose_globalGS) kf c a mid digest ⊢
      ∃ (σ : NetSlotGS) (Svc : GrpcSvc GF),
        grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc ∗
        ⌜Svc snapshotPath = some (snapshotEntry restore.bootImage digest)⌝ := by
  iintro Ha
  ihave ⟨%σ, #Ha⟩ := snapshotAddrAt_local kf c a mid digest $$ Ha
  iexists σ, withSnapshot (etcdSvcMaintW c.view none mid (hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk)
    (kvFloorSeen (kf mid))) restore.bootImage digest
  iframe Ha
  ipureintro
  exact withSnapshot_entry c.view none mid _ _ rfl restore.bootImage digest

end localHeap
end Perennial.EtcdGrove.etcd_dist
end
