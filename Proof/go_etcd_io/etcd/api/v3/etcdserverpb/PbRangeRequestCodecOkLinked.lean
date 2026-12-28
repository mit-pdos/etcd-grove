/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RangeRequest`, closed** (#37 S4.3, 2026-12-03):
`pbRangeReqC_codecOk` and `pbRangeReqC_ownedOk` (`PbRangeRequestCodecOk.lean`) applied to the proofs of
`RangeRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`RangeRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelReset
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

theorem RangeRequest.wp_PbModelSize : RangeRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem RangeRequest.wp_PbModelSizeOwned : RangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  RangeRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem RangeRequest.wp_PbModelAppend : RangeRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendBytes.wp models_lab.pbcodec.EncodeBool.wp

theorem RangeRequest.wp_PbModelDecodeField : RangeRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem RangeRequest.wp_PbModelDecode : RangeRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp RangeRequest.wp_PbModelDecodeField

theorem RangeRequest.wp_PbModelUnmarshal : RangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelUnmarshal.wp_proof RangeRequest.wp_PbModelDecode

theorem RangeRequest.wp_PbModelClone : RangeRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  RangeRequest.PbModelClone.wp_proof RangeRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.RangeRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbRangeReqC_codecOk_linked : PbCodecOk (pbRangeReqC (GF := GF)) :=
  pbRangeReqC_codecOk RangeRequest.wp_PbModelSize RangeRequest.wp_PbModelAppend
    RangeRequest.PbModelIsInit.wp_proof RangeRequest.PbModelIsNil.wp_proof RangeRequest.wp_PbModelUnmarshal
    RangeRequest.wp_PbModelClone

/-- **`etcdserverpb.RangeRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbRangeReqC_ownedOk_linked : PbOwnedOk (pbRangeReqC (GF := GF)) pbRangeReqO :=
  pbRangeReqC_ownedOk RangeRequest.wp_PbModelSizeOwned RangeRequest.wp_PbModelAppend
    RangeRequest.PbModelIsInit.wp_proof RangeRequest.PbModelIsNil.wp_proof RangeRequest.wp_PbModelUnmarshal
    RangeRequest.PbModelReset.wp_proof

/-- **`pbRangeReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbRangeReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbRangeReqC (GF := GF)) pbRangeReqO :=
  pbMarshalFailOk_of_total _ _ pbRangeReqC_codecOk_linked
    pbRangeReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.RangeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbRangeReqC_exactOk_linked : PbExactOk (pbRangeReqC (GF := GF)) pbRangeReqO
    (fun c => (pbRangeReqC (GF := GF)).data.marshals ((pbRangeReqC (GF := GF)).data.modelOf c)) :=
  pbRangeReqC_exactOk RangeRequest.wp_PbModelSize RangeRequest.wp_PbModelSizeOwned RangeRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbRangeReqC_codecOk_linked
#print axioms pbRangeReqC_ownedOk_linked
#print axioms pbRangeReqC_exactOk_linked
#print axioms pbRangeReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
