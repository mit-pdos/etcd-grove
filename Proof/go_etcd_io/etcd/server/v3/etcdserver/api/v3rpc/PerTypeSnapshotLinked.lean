/- Stream models for /etcdserverpb.Maintenance/Snapshot.
The two store laws and codec proofs live in SnapshotStoreLinked. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotStoreLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem snapshotReqWireLen : ∃ m, (pbSnapshotRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by change 0 < grpcMsgMax; decide⟩

theorem snapshotRegReqSat [etcdserverpb.Assumptions] : (pbSnapshotRequestT (GF := GF)).ReqSat :=
  pbSnapshotRequestT_reqSat

theorem snapshotRegRepSat [etcdserverpb.Assumptions] : (pbSnapshotResponseT (GF := GF)).RepSat :=
  pbSnapshotResponseT_repSat

/-- The single request of a Snapshot stream uses the empty request model. -/
axiom pbSnapshotRequestT_reg :
    streamReqModelOf GF etcdserverpb.SnapshotRequest.ty = some (pbSnapshotRequestT (GF := GF))

/-- `pbSnapshotRequestT` may be used (registered). -/
theorem pbSnapshotRequestT_ok : streamReqOk (pbSnapshotRequestT (GF := GF)) := .of_reg rfl pbSnapshotRequestT_reg

/-- Each Snapshot response carries a chunk or the final checksum. -/
axiom pbSnapshotResponseT_reg :
    streamRepModelOf GF etcdserverpb.SnapshotResponse.ty = some (pbSnapshotResponseT (GF := GF))

/-- `pbSnapshotResponseT` may be used (registered). -/
theorem pbSnapshotResponseT_ok : streamRepOk (pbSnapshotResponseT (GF := GF)) := .of_reg rfl pbSnapshotResponseT_reg

end Perennial.EtcdGrove
end
