/- Serve and the client must agree on one Snapshot entry, including the
exact completion predicate. Other entries in the table are unrestricted. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCompletionLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotDescriptorLinked
public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeSnapshotLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode EtcdPb Net go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [go_etcd_io.etcd.client.v3.Assumptions] [HasExt reflectExt]

abbrev snapshotPath : GoString := go!"/etcdserverpb.Maintenance/Snapshot"

/-- The address is chosen before the Maintenance constructor returns its
header. Learn both IDs from the same completed stream as the image. -/
def downloaded (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) : IProp GF :=
  iprop(∃ cid mid : w64, completed cid mid accept digest xs)

abbrev snapshotEntry (accept : Data → Nat → Prop) (digest : List w8 → List w8) : GrpcSvcEntry GF :=
  .streamEnd ⟨(pbSnapshotRequestT (GF := GF)).wire, (pbSnapshotResponseT (GF := GF)).wire,
    fun _ _ => iprop(True), fun _ sg => delivery sg accept digest,
    fun _ => snapshotSpec accept digest⟩ (fun _ => downloaded accept digest)

/-- Every registration of this path selects the proved handler and receiver. -/
theorem serves_snapshot (ics sics : List GoFunc)
    (regs sregs : List (GoString × GoFunc × GoInterface))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (p : Loc)
    (q pw ql pc pa : Loc) (hregs : v3rpc.serverRegsOk q pw ql pc pa p regs sregs) :
    grpcStreamRunEndOk (Req := pbSnapshotRequestT.toStreamMsg) (Rep := pbSnapshotResponseT.toStreamMsg)
      (@! etcdserverpb._Maintenance_Snapshot_Handler)
      (GoInterface.ok ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩) sics
      (fun _ _ => iprop(True)) (fun _ => snapshotSpec accept digest)
      (fun _ => downloaded accept digest) ⊢
    grpcServesEnt (GF := GF) ics sics regs sregs snapshotPath (snapshotEntry accept digest) := by
  obtain ⟨hrs, hsrs, _, hsregs, _, hnd⟩ := hregs
  rw [List.map_append] at hnd
  have hlast : snapshotPath ∈ sregs.map Prod.fst := by
    rw [hsregs, List.map_append]
    exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
  obtain ⟨_, hsnd, hdisj⟩ := List.nodup_append.mp hnd
  have hunary : snapshotPath ∉ regs.map Prod.fst :=
    fun h => hdisj _ h _ hlast rfl
  have hreg : ∀ mh srv, (snapshotPath, mh, srv) ∈ sregs →
      #mh = (@! etcdserverpb._Maintenance_Snapshot_Handler) ∧
      srv = GoInterface.ok ⟨go.GoType.PointerType authMaintenanceServer.ty, #p⟩ := by
    intro mh srv hh
    rw [hsregs] at hh hsnd
    rw [List.map_append] at hsnd
    rcases List.mem_append.mp hh with hpre | hh
    · exact False.elim ((List.nodup_append.mp hsnd).2.2 _
        (List.mem_map.mpr ⟨_, hpre, rfl⟩) _ (List.mem_singleton.mpr rfl) rfl)
    · have he := List.mem_singleton.mp hh
      cases he
      exact ⟨rfl, rfl⟩
  unfold snapshotEntry grpcServesEnt grpcServesEntOf
  iintro Hrun
  isplitr
  · ipureintro; exact hunary
  iintro %mh %srv %h
  obtain ⟨hm, rfl⟩ := hreg mh srv h
  rw [hm]
  iexists pbSnapshotRequestT, pbSnapshotResponseT, (fun _ _ => iprop(True)),
    (fun _ sg => delivery sg accept digest), (fun _ => snapshotSpec accept digest),
    (fun _ _ => iprop(True)), (fun _ => snapshotSpec accept digest),
    (fun _ sg => delivery sg accept digest), (fun _ => downloaded accept digest)
  iframe Hrun
  isplitr
  · ipureintro; exact ⟨pbSnapshotRequestT_ok, pbSnapshotResponseT_ok, rfl⟩
  isplitr
  · iintro !> %i %m H; iexact H
  isplitr
  · iintro !> %md %sg; unfold snapshotSpec; ipureintro; rfl
  iintro !> %md %sg %j %m H; iexact H

/-- A singleton target needs no agreement axiom about delivered messages. -/
theorem registered_snapshot [hnet : HasExt netExt] [π : NetProtoGS] [σ : NetSlotGS]
    (a : GoString) (Svc : GrpcSvc GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (h : Svc snapshotPath = some (snapshotEntry accept digest)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      grpcAddrAt (Gg := hG.goose_globalGS) a Svc ⊢
      registered [a] accept digest (some (fun _ => downloaded accept digest)) := by
  simp only [registered]
  iintro ⟨Hdesc, #Ha⟩
  isplitl [Hdesc]
  · iapply snapshotDescriptor_of_init $$ Hdesc
  unfold isGrpcStreamsEndMd
  iintro !> %a' %ha
  have he : a' = a := List.mem_singleton.mp ha
  subst a'
  iexists hnet, π, σ
  iapply (grpcStreamEndSvcAt_of_addr (Gg := hG.goose_globalGS) (π := π) (σ := σ)
    a snapshotPath Svc req.wire pbSnapshotResponseT.wire (fun _ _ => iprop(True))
    (fun _ sg => delivery sg accept digest) (svcSpec accept digest a)
    (fun _ => downloaded accept digest) h)
  iframe Ha
  iintro !> %md %sg
  unfold svcSpec
  ipureintro; rfl

end Perennial.EtcdGrove.backend.SnapshotPipe
