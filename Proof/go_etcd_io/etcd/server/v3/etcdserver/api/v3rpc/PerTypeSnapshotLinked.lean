/- Stream models for /etcdserverpb.Maintenance/Snapshot.
The two store laws and codec proofs live in SnapshotStoreLinked. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotStoreLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

theorem snapshotReqWireLen : ∃ m, (pbSnapshotRequestT (GF := GF)).wireLen m < grpcMsgMax :=
  ⟨⟨[]⟩, by change 0 < grpcMsgMax; decide⟩

theorem snapshotRegReqSat [etcdserverpb.Assumptions] : (pbSnapshotRequestT (GF := GF)).ReqSat :=
  pbSnapshotRequestT_reqSat

theorem snapshotRegRepSat [etcdserverpb.Assumptions] : (pbSnapshotResponseT (GF := GF)).RepSat :=
  pbSnapshotResponseT_repSat

omit [go.Semantics] in
/-- Snapshot models include their complete wire content. The identity
projection therefore suffices for both directions of the stream. -/
private theorem snapshotCodecWire {T : StreamMsg GF} {enc : T.M → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toM : I.data.C → T.M}
    (h : T.CodecAtE enc I O toM) : T.CodecAtW id enc I O toM := by
  obtain ⟨ht, he, hs, ho, hd⟩ := h
  refine ⟨ht, he, hs, ho, ?_, ?_⟩
  · intro l c hu hi hc m hm
    change m = toM c at hm
    subst m
    exact hd l c hu hi hc
  · intro m m' hm
    change m = m' at hm
    subst m'
    exact ⟨rfl, rfl, fun _ => .rfl, fun _ => .rfl⟩

variable [etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

theorem pbSnapshotRequestT_ok : streamReqOk (pbSnapshotRequestT (GF := GF)) :=
  .of_exact pbSnapshotReqC pbSnapshotReqO
    (pbgen_etcdserverpb_SnapshotRequest etcdserverpb.SnapshotRequest.ty.eq_1) snapshotRegReqSat.1
    pbSnapshotReqC_codecOk_linked pbSnapshotReqC_ownedOk_linked pbSnapshotReqC_exactOk_linked
    (snapshotCodecWire pbSnapshotRequestT_codecAt) rfl

theorem pbSnapshotResponseT_ok [mvccpb.Assumptions] :
    streamRepOk (pbSnapshotResponseT (GF := GF)) :=
  .of_exact pbSnapshotRespC pbSnapshotRespO
    (pbgen_etcdserverpb_SnapshotResponse etcdserverpb.SnapshotResponse.ty.eq_1) snapshotRegRepSat.1
    pbSnapshotRespC_codecOk_linked pbSnapshotRespC_ownedOk_linked pbSnapshotRespC_exactOk_linked
    (snapshotCodecWire pbSnapshotResponseT_codecAt) rfl

end Perennial.EtcdGrove
end
