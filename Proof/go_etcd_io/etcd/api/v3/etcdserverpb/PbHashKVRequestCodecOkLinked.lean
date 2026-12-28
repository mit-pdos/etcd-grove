/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.HashKVRequest`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbHashKVReqC_codecOk` and `pbHashKVReqC_ownedOk` (`PbHashKVRequestCodecOk.lean`) applied to the proofs of
`HashKVRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`HashKVRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest__PbModelReset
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

theorem HashKVRequest.wp_PbModelSize : HashKVRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem HashKVRequest.wp_PbModelSizeOwned : HashKVRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem HashKVRequest.wp_PbModelAppend : HashKVRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem HashKVRequest.wp_PbModelDecodeField : HashKVRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem HashKVRequest.wp_PbModelDecode : HashKVRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp HashKVRequest.wp_PbModelDecodeField

theorem HashKVRequest.wp_PbModelUnmarshal : HashKVRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelUnmarshal.wp_proof HashKVRequest.wp_PbModelDecode

theorem HashKVRequest.wp_PbModelClone : HashKVRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  HashKVRequest.PbModelClone.wp_proof HashKVRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.HashKVRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbHashKVReqC_codecOk_linked : PbCodecOk (pbHashKVReqC (GF := GF)) :=
  pbHashKVReqC_codecOk HashKVRequest.wp_PbModelSize HashKVRequest.wp_PbModelAppend
    HashKVRequest.PbModelIsInit.wp_proof HashKVRequest.PbModelIsNil.wp_proof HashKVRequest.wp_PbModelUnmarshal
    HashKVRequest.wp_PbModelClone

/-- **`etcdserverpb.HashKVRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbHashKVReqC_ownedOk_linked : PbOwnedOk (pbHashKVReqC (GF := GF)) pbHashKVReqO :=
  pbHashKVReqC_ownedOk HashKVRequest.wp_PbModelSizeOwned HashKVRequest.wp_PbModelAppend
    HashKVRequest.PbModelIsInit.wp_proof HashKVRequest.PbModelIsNil.wp_proof HashKVRequest.wp_PbModelUnmarshal
    HashKVRequest.PbModelReset.wp_proof

/-- **`pbHashKVReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbHashKVReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbHashKVReqC (GF := GF)) pbHashKVReqO :=
  pbMarshalFailOk_of_total _ _ pbHashKVReqC_codecOk_linked
    pbHashKVReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.HashKVRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbHashKVReqC_exactOk_linked : PbExactOk (pbHashKVReqC (GF := GF)) pbHashKVReqO
    (fun c => (pbHashKVReqC (GF := GF)).data.marshals ((pbHashKVReqC (GF := GF)).data.modelOf c)) :=
  pbHashKVReqC_exactOk HashKVRequest.wp_PbModelSize HashKVRequest.wp_PbModelSizeOwned HashKVRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbHashKVReqC_codecOk_linked
#print axioms pbHashKVReqC_ownedOk_linked
#print axioms pbHashKVReqC_exactOk_linked
#print axioms pbHashKVReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
