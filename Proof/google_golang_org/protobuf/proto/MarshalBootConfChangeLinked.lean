/-
**`proto.Marshal` of a bootstrap conf change, linked** (#37 stage S3d, 2026-12-03): the theorem
`proto.MarshalBootConfChange.wp_proof` (until then the trust-boundary axiom the examples' bootstrap logs
pass to `bootMarshal_of_spec`, `Proof/go_etcd_io/raft/v3/BootMarshal.lean`) applied to its callees' proofs
(the model's `modelOf` and `growcap`, raftpb `ConfChange`'s `PbModelSize`/`PbModelAppend`/
`PbModelIsInit`/`PbModelIsNil`, pbcodec's encoders, Perennial's `sync/atomic`): what the examples'
linking modules pass in its place. A linking module of its own, so that they need not import raft's
`Link`; raft's `Link` does not link this function (no raft proof calls it).
-/
module

public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChange
public import Proof.google_golang_org.protobuf.proto.modelOfTyped
public import Proof.google_golang_org.protobuf.proto.growcap
public import Proof.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelSize
public import Proof.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelAppend
public import Proof.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelIsInit
public import Proof.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelIsNil
public import Net.Proof.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.AppendVarint
public import Net.Proof.models_lab.pbcodec.AppendTag
public import Net.Proof.models_lab.pbcodec.AppendBytes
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

/-- `proto.Marshal` of a bootstrap conf change (`proto.MarshalBootConfChange.spec`), linked. -/
theorem proto.wp_MarshalBootConfChange :
    proto.MarshalBootConfChange.spec (GF := GF) (hG := hG) :=
  proto.MarshalBootConfChange.wp_proof proto.modelOfTyped.wp_proof proto.growcap.wp_proof
    (raftpb.ConfChange.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp_proof
      _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32)
    (raftpb.ConfChange.PbModelAppend.wp_proof
      (models_lab.pbcodec.AppendTag.wp_proof models_lab.pbcodec.AppendVarint.wp_proof)
      models_lab.pbcodec.AppendVarint.wp_proof
      (models_lab.pbcodec.AppendBytes.wp_proof models_lab.pbcodec.AppendVarint.wp_proof))
    raftpb.ConfChange.PbModelIsInit.wp_proof raftpb.ConfChange.PbModelIsNil.wp_proof

end links

end EtcdGrove
end Perennial
