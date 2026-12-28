/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.CompactionRequest`, closed** (#37 S4.3, 2026-12-03):
`pbCompactReqC_codecOk` and `pbCompactReqC_ownedOk` (`PbCompactionRequestCodecOk.lean`) applied to the proofs of
`CompactionRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`CompactionRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionRequest__PbModelReset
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

theorem CompactionRequest.wp_PbModelSize : CompactionRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem CompactionRequest.wp_PbModelSizeOwned : CompactionRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem CompactionRequest.wp_PbModelAppend : CompactionRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem CompactionRequest.wp_PbModelDecodeField : CompactionRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem CompactionRequest.wp_PbModelDecode : CompactionRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp CompactionRequest.wp_PbModelDecodeField

theorem CompactionRequest.wp_PbModelUnmarshal : CompactionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelUnmarshal.wp_proof CompactionRequest.wp_PbModelDecode

theorem CompactionRequest.wp_PbModelClone : CompactionRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  CompactionRequest.PbModelClone.wp_proof CompactionRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.CompactionRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbCompactReqC_codecOk_linked : PbCodecOk (pbCompactReqC (GF := GF)) :=
  pbCompactReqC_codecOk CompactionRequest.wp_PbModelSize CompactionRequest.wp_PbModelAppend
    CompactionRequest.PbModelIsInit.wp_proof CompactionRequest.PbModelIsNil.wp_proof CompactionRequest.wp_PbModelUnmarshal
    CompactionRequest.wp_PbModelClone

/-- **`etcdserverpb.CompactionRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbCompactReqC_ownedOk_linked : PbOwnedOk (pbCompactReqC (GF := GF)) pbCompactReqO :=
  pbCompactReqC_ownedOk CompactionRequest.wp_PbModelSizeOwned CompactionRequest.wp_PbModelAppend
    CompactionRequest.PbModelIsInit.wp_proof CompactionRequest.PbModelIsNil.wp_proof CompactionRequest.wp_PbModelUnmarshal
    CompactionRequest.PbModelReset.wp_proof

/-- **`pbCompactReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbCompactReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbCompactReqC (GF := GF)) pbCompactReqO :=
  pbMarshalFailOk_of_total _ _ pbCompactReqC_codecOk_linked
    pbCompactReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.CompactionRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbCompactReqC_exactOk_linked : PbExactOk (pbCompactReqC (GF := GF)) pbCompactReqO
    (fun c => (pbCompactReqC (GF := GF)).data.marshals ((pbCompactReqC (GF := GF)).data.modelOf c)) :=
  pbCompactReqC_exactOk CompactionRequest.wp_PbModelSize CompactionRequest.wp_PbModelSizeOwned CompactionRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbCompactReqC_codecOk_linked
#print axioms pbCompactReqC_ownedOk_linked
#print axioms pbCompactReqC_exactOk_linked
#print axioms pbCompactReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
