/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DeleteRangeRequest`, closed** (#37 S4.3, 2026-12-03):
`pbDelRangeReqC_codecOk` and `pbDelRangeReqC_ownedOk` (`PbDeleteRangeRequestCodecOk.lean`) applied to the proofs of
`DeleteRangeRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DeleteRangeRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelReset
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

theorem DeleteRangeRequest.wp_PbModelSize : DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DeleteRangeRequest.wp_PbModelSizeOwned : DeleteRangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DeleteRangeRequest.wp_PbModelAppend : DeleteRangeRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendBytes.wp models_lab.pbcodec.EncodeBool.wp

theorem DeleteRangeRequest.wp_PbModelDecodeField : DeleteRangeRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem DeleteRangeRequest.wp_PbModelDecode : DeleteRangeRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DeleteRangeRequest.wp_PbModelDecodeField

theorem DeleteRangeRequest.wp_PbModelUnmarshal : DeleteRangeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelUnmarshal.wp_proof DeleteRangeRequest.wp_PbModelDecode

theorem DeleteRangeRequest.wp_PbModelClone : DeleteRangeRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  DeleteRangeRequest.PbModelClone.wp_proof DeleteRangeRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.DeleteRangeRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDelRangeReqC_codecOk_linked : PbCodecOk (pbDelRangeReqC (GF := GF)) :=
  pbDelRangeReqC_codecOk DeleteRangeRequest.wp_PbModelSize DeleteRangeRequest.wp_PbModelAppend
    DeleteRangeRequest.PbModelIsInit.wp_proof DeleteRangeRequest.PbModelIsNil.wp_proof DeleteRangeRequest.wp_PbModelUnmarshal
    DeleteRangeRequest.wp_PbModelClone

/-- **`etcdserverpb.DeleteRangeRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDelRangeReqC_ownedOk_linked : PbOwnedOk (pbDelRangeReqC (GF := GF)) pbDelRangeReqO :=
  pbDelRangeReqC_ownedOk DeleteRangeRequest.wp_PbModelSizeOwned DeleteRangeRequest.wp_PbModelAppend
    DeleteRangeRequest.PbModelIsInit.wp_proof DeleteRangeRequest.PbModelIsNil.wp_proof DeleteRangeRequest.wp_PbModelUnmarshal
    DeleteRangeRequest.PbModelReset.wp_proof

/-- **`pbDelRangeReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbDelRangeReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbDelRangeReqC (GF := GF)) pbDelRangeReqO :=
  pbMarshalFailOk_of_total _ _ pbDelRangeReqC_codecOk_linked
    pbDelRangeReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.DeleteRangeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDelRangeReqC_exactOk_linked : PbExactOk (pbDelRangeReqC (GF := GF)) pbDelRangeReqO
    (fun c => (pbDelRangeReqC (GF := GF)).data.marshals ((pbDelRangeReqC (GF := GF)).data.modelOf c)) :=
  pbDelRangeReqC_exactOk DeleteRangeRequest.wp_PbModelSize DeleteRangeRequest.wp_PbModelSizeOwned DeleteRangeRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDelRangeReqC_codecOk_linked
#print axioms pbDelRangeReqC_ownedOk_linked
#print axioms pbDelRangeReqC_exactOk_linked
#print axioms pbDelRangeReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
