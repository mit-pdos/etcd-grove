/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.PutRequest`, closed** (#37 S4.1, 2026-12-03):
`pbPutReqC_codecOk` and `pbPutReqC_ownedOk` (`PbPutRequestCodecOk.lean`) applied to the proofs of
`PutRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`PutRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PutRequest__PbModelReset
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

theorem PutRequest.wp_PbModelSize : PutRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem PutRequest.wp_PbModelSizeOwned : PutRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  PutRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem PutRequest.wp_PbModelAppend : PutRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    models_lab.pbcodec.AppendBytes.wp models_lab.pbcodec.EncodeBool.wp

theorem PutRequest.wp_PbModelDecodeField : PutRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem PutRequest.wp_PbModelDecode : PutRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp PutRequest.wp_PbModelDecodeField

theorem PutRequest.wp_PbModelUnmarshal : PutRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelUnmarshal.wp_proof PutRequest.wp_PbModelDecode

theorem PutRequest.wp_PbModelClone : PutRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  PutRequest.PbModelClone.wp_proof PutRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.PutRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbPutReqC_codecOk_linked : PbCodecOk (pbPutReqC (GF := GF)) :=
  pbPutReqC_codecOk PutRequest.wp_PbModelSize PutRequest.wp_PbModelAppend
    PutRequest.PbModelIsInit.wp_proof PutRequest.PbModelIsNil.wp_proof PutRequest.wp_PbModelUnmarshal
    PutRequest.wp_PbModelClone

/-- **`etcdserverpb.PutRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbPutReqC_ownedOk_linked : PbOwnedOk (pbPutReqC (GF := GF)) pbPutReqO :=
  pbPutReqC_ownedOk PutRequest.wp_PbModelSizeOwned PutRequest.wp_PbModelAppend
    PutRequest.PbModelIsInit.wp_proof PutRequest.PbModelIsNil.wp_proof PutRequest.wp_PbModelUnmarshal
    PutRequest.PbModelReset.wp_proof

/-- **`pbPutReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbPutReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbPutReqC (GF := GF)) pbPutReqO :=
  pbMarshalFailOk_of_total _ _ pbPutReqC_codecOk_linked
    pbPutReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.PutRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbPutReqC_exactOk_linked : PbExactOk (pbPutReqC (GF := GF)) pbPutReqO
    (fun c => (pbPutReqC (GF := GF)).data.marshals ((pbPutReqC (GF := GF)).data.modelOf c)) :=
  pbPutReqC_exactOk PutRequest.wp_PbModelSize PutRequest.wp_PbModelSizeOwned PutRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbPutReqC_codecOk_linked
#print axioms pbPutReqC_ownedOk_linked
#print axioms pbPutReqC_exactOk_linked
#print axioms pbPutReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
