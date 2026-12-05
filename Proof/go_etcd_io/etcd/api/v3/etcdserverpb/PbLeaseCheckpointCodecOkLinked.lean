/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseCheckpoint`, closed** (#37 IRR step 1, 2026-12-04):
`pbLeaseCheckpointC_codecOk` and `pbLeaseCheckpointC_ownedOk` (`PbLeaseCheckpointCodecOk.lean`) applied to the proofs of
`LeaseCheckpoint`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseCheckpoint`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem LeaseCheckpoint.wp_PbModelSize : LeaseCheckpoint.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseCheckpoint.wp_PbModelSizeOwned : LeaseCheckpoint.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseCheckpoint.wp_PbModelAppend : LeaseCheckpoint.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeaseCheckpoint.wp_PbModelDecodeField : LeaseCheckpoint.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseCheckpoint.wp_PbModelDecode : LeaseCheckpoint.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseCheckpoint.wp_PbModelDecodeField

theorem LeaseCheckpoint.wp_PbModelUnmarshal : LeaseCheckpoint.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelUnmarshal.wp_proof LeaseCheckpoint.wp_PbModelDecode

theorem LeaseCheckpoint.wp_PbModelClone : LeaseCheckpoint.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseCheckpoint.PbModelClone.wp_proof LeaseCheckpoint.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseCheckpoint`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointC_codecOk_linked : PbCodecOk (pbLeaseCheckpointC (GF := GF)) :=
  pbLeaseCheckpointC_codecOk LeaseCheckpoint.wp_PbModelSize LeaseCheckpoint.wp_PbModelAppend
    LeaseCheckpoint.PbModelIsInit.wp_proof LeaseCheckpoint.PbModelIsNil.wp_proof LeaseCheckpoint.wp_PbModelUnmarshal
    LeaseCheckpoint.wp_PbModelClone

/-- **`etcdserverpb.LeaseCheckpoint`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseCheckpointC_ownedOk_linked : PbOwnedOk (pbLeaseCheckpointC (GF := GF)) pbLeaseCheckpointO :=
  pbLeaseCheckpointC_ownedOk LeaseCheckpoint.wp_PbModelSizeOwned LeaseCheckpoint.wp_PbModelAppend
    LeaseCheckpoint.PbModelIsInit.wp_proof LeaseCheckpoint.PbModelIsNil.wp_proof LeaseCheckpoint.wp_PbModelUnmarshal
    LeaseCheckpoint.PbModelReset.wp_proof

/-- **`pbLeaseCheckpointC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseCheckpointC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseCheckpointC (GF := GF)) pbLeaseCheckpointO :=
  pbMarshalFailOk_of_total _ _ pbLeaseCheckpointC_codecOk_linked
    pbLeaseCheckpointC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseCheckpointC_codecOk_linked
#print axioms pbLeaseCheckpointC_ownedOk_linked
#print axioms pbLeaseCheckpointC_marshalFailOk_linked

end EtcdGrove
end Perennial
