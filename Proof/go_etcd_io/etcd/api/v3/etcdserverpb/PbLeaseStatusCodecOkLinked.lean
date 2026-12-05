/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseStatus`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseStatusC_codecOk` and `pbLeaseStatusC_ownedOk` (`PbLeaseStatusCodecOk.lean`) applied to the proofs of
`LeaseStatus`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseStatus`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatusCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelReset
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

theorem LeaseStatus.wp_PbModelSize : LeaseStatus.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseStatus.wp_PbModelSizeOwned : LeaseStatus.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseStatus.wp_PbModelAppend : LeaseStatus.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeaseStatus.wp_PbModelDecodeField : LeaseStatus.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseStatus.wp_PbModelDecode : LeaseStatus.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseStatus.wp_PbModelDecodeField

theorem LeaseStatus.wp_PbModelUnmarshal : LeaseStatus.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelUnmarshal.wp_proof LeaseStatus.wp_PbModelDecode

theorem LeaseStatus.wp_PbModelClone : LeaseStatus.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseStatus.PbModelClone.wp_proof LeaseStatus.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseStatus`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseStatusC_codecOk_linked : PbCodecOk (pbLeaseStatusC (GF := GF)) :=
  pbLeaseStatusC_codecOk LeaseStatus.wp_PbModelSize LeaseStatus.wp_PbModelAppend
    LeaseStatus.PbModelIsInit.wp_proof LeaseStatus.PbModelIsNil.wp_proof LeaseStatus.wp_PbModelUnmarshal
    LeaseStatus.wp_PbModelClone

/-- **`etcdserverpb.LeaseStatus`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseStatusC_ownedOk_linked : PbOwnedOk (pbLeaseStatusC (GF := GF)) pbLeaseStatusO :=
  pbLeaseStatusC_ownedOk LeaseStatus.wp_PbModelSizeOwned LeaseStatus.wp_PbModelAppend
    LeaseStatus.PbModelIsInit.wp_proof LeaseStatus.PbModelIsNil.wp_proof LeaseStatus.wp_PbModelUnmarshal
    LeaseStatus.PbModelReset.wp_proof

/-- **`pbLeaseStatusC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseStatusC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseStatusC (GF := GF)) pbLeaseStatusO :=
  pbMarshalFailOk_of_total _ _ pbLeaseStatusC_codecOk_linked
    pbLeaseStatusC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseStatusC_codecOk_linked
#print axioms pbLeaseStatusC_ownedOk_linked
#print axioms pbLeaseStatusC_marshalFailOk_linked

end EtcdGrove
end Perennial
