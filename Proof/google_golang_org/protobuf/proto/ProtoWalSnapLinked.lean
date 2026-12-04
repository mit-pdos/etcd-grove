/-
**`proto.Clone` of a WAL record's conf state and `proto.Size` of a snapshot, linked** (#37 crash line,
2026-12-04): `proto.CloneWalCs.wp_proof` and `proto.SizeSnapshot.wp_proof` (until then proposed hypotheses of
`recoverSnapshot`'s proof) applied by hand to their callees' proofs (the model's `modelOf`, raftpb
`ConfState`'s `PbModelClone`/`PbModelMergeFrom`, the `PbModelSize` of `Snapshot`, `SnapshotMetadata` and
`ConfState`, pbcodec's `SizeVarint`/`EncodeBool`, Perennial's `sync/atomic`): what the server's `Link` passes
for `recoverSnapshot`'s two `proto` callees (`=` entries). A linking module of its own, as
`MarshalBootConfChangeLinked`, so that its importers need not import raft's `Link`; neither raft's nor the
server's `Link` links these functions. `#print axioms` of both: Lean's three only.
-/
module

public import Proof.google_golang_org.protobuf.proto.CloneWalCs
public import Proof.google_golang_org.protobuf.proto.SizeSnapshot
public import Proof.google_golang_org.protobuf.proto.modelOfTyped
public import Proof.go_etcd_io.raft.v3.raftpb.ConfState__PbModelClone
public import Proof.go_etcd_io.raft.v3.raftpb.ConfState__PbModelMergeFrom
public import Proof.go_etcd_io.raft.v3.raftpb.ConfState__PbModelSize
public import Proof.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelSize
public import Proof.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelSize
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.EncodeBool
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `proto.Clone` of a WAL record's frozen conf state (`proto.CloneWalCs.spec`), linked. -/
theorem proto.CloneWalCs.wp_proof_linked :
    proto.CloneWalCs.spec (GF := GF) (hG := hG) :=
  proto.CloneWalCs.wp_proof proto.modelOfTyped.wp_proof
    (raftpb.ConfState.PbModelClone.wp_proof raftpb.ConfState.PbModelMergeFrom.wp_proof)

/-- `proto.Size` of an owned snapshot at its content (`proto.SizeSnapshot.spec`), linked. -/
theorem proto.SizeSnapshot.wp_proof_linked :
    proto.SizeSnapshot.spec (GF := GF) (hG := hG) :=
  proto.SizeSnapshot.wp_proof proto.modelOfTyped.wp_proof
    (raftpb.Snapshot.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp_proof
      _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32
      (raftpb.SnapshotMetadata.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp_proof
        _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32
        (raftpb.ConfState.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp_proof
          models_lab.pbcodec.EncodeBool.wp_proof
          _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32)))

end links

end EtcdGrove
end Perennial

-- the axioms of both: Lean's only
#print axioms Perennial.EtcdGrove.proto.CloneWalCs.wp_proof_linked
#print axioms Perennial.EtcdGrove.proto.SizeSnapshot.wp_proof_linked
