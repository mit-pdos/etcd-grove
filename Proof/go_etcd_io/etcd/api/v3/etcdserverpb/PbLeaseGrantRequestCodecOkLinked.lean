/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseGrantRequest`, closed** (#37 S4.3, 2026-12-03):
`pbLeaseGrantReqC_codecOk` and `pbLeaseGrantReqC_ownedOk` (`PbLeaseGrantRequestCodecOk.lean`) applied to the proofs of
`LeaseGrantRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeaseGrantRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantRequest__PbModelReset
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

theorem LeaseGrantRequest.wp_PbModelSize : LeaseGrantRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseGrantRequest.wp_PbModelSizeOwned : LeaseGrantRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeaseGrantRequest.wp_PbModelAppend : LeaseGrantRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeaseGrantRequest.wp_PbModelDecodeField : LeaseGrantRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeaseGrantRequest.wp_PbModelDecode : LeaseGrantRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeaseGrantRequest.wp_PbModelDecodeField

theorem LeaseGrantRequest.wp_PbModelUnmarshal : LeaseGrantRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelUnmarshal.wp_proof LeaseGrantRequest.wp_PbModelDecode

theorem LeaseGrantRequest.wp_PbModelClone : LeaseGrantRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseGrantRequest.PbModelClone.wp_proof LeaseGrantRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeaseGrantRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseGrantReqC_codecOk_linked : PbCodecOk (pbLeaseGrantReqC (GF := GF)) :=
  pbLeaseGrantReqC_codecOk LeaseGrantRequest.wp_PbModelSize LeaseGrantRequest.wp_PbModelAppend
    LeaseGrantRequest.PbModelIsInit.wp_proof LeaseGrantRequest.PbModelIsNil.wp_proof LeaseGrantRequest.wp_PbModelUnmarshal
    LeaseGrantRequest.wp_PbModelClone

/-- **`etcdserverpb.LeaseGrantRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseGrantReqC_ownedOk_linked : PbOwnedOk (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO :=
  pbLeaseGrantReqC_ownedOk LeaseGrantRequest.wp_PbModelSizeOwned LeaseGrantRequest.wp_PbModelAppend
    LeaseGrantRequest.PbModelIsInit.wp_proof LeaseGrantRequest.PbModelIsNil.wp_proof LeaseGrantRequest.wp_PbModelUnmarshal
    LeaseGrantRequest.PbModelReset.wp_proof

/-- **`pbLeaseGrantReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeaseGrantReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO :=
  pbMarshalFailOk_of_total _ _ pbLeaseGrantReqC_codecOk_linked
    pbLeaseGrantReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.LeaseGrantRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseGrantReqC_exactOk_linked : PbExactOk (pbLeaseGrantReqC (GF := GF)) pbLeaseGrantReqO
    (fun c => (pbLeaseGrantReqC (GF := GF)).data.marshals ((pbLeaseGrantReqC (GF := GF)).data.modelOf c)) :=
  pbLeaseGrantReqC_exactOk LeaseGrantRequest.wp_PbModelSize LeaseGrantRequest.wp_PbModelSizeOwned LeaseGrantRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseGrantReqC_codecOk_linked
#print axioms pbLeaseGrantReqC_ownedOk_linked
#print axioms pbLeaseGrantReqC_exactOk_linked
#print axioms pbLeaseGrantReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
