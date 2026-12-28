/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MoveLeaderRequest`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbMoveLeaderReqC_codecOk` and `pbMoveLeaderReqC_ownedOk` (`PbMoveLeaderRequestCodecOk.lean`) applied to the proofs of
`MoveLeaderRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MoveLeaderRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MoveLeaderRequest__PbModelReset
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

theorem MoveLeaderRequest.wp_PbModelSize : MoveLeaderRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MoveLeaderRequest.wp_PbModelSizeOwned : MoveLeaderRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MoveLeaderRequest.wp_PbModelAppend : MoveLeaderRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem MoveLeaderRequest.wp_PbModelDecodeField : MoveLeaderRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem MoveLeaderRequest.wp_PbModelDecode : MoveLeaderRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MoveLeaderRequest.wp_PbModelDecodeField

theorem MoveLeaderRequest.wp_PbModelUnmarshal : MoveLeaderRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelUnmarshal.wp_proof MoveLeaderRequest.wp_PbModelDecode

theorem MoveLeaderRequest.wp_PbModelClone : MoveLeaderRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MoveLeaderRequest.PbModelClone.wp_proof MoveLeaderRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MoveLeaderRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMoveLeaderReqC_codecOk_linked : PbCodecOk (pbMoveLeaderReqC (GF := GF)) :=
  pbMoveLeaderReqC_codecOk MoveLeaderRequest.wp_PbModelSize MoveLeaderRequest.wp_PbModelAppend
    MoveLeaderRequest.PbModelIsInit.wp_proof MoveLeaderRequest.PbModelIsNil.wp_proof MoveLeaderRequest.wp_PbModelUnmarshal
    MoveLeaderRequest.wp_PbModelClone

/-- **`etcdserverpb.MoveLeaderRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMoveLeaderReqC_ownedOk_linked : PbOwnedOk (pbMoveLeaderReqC (GF := GF)) pbMoveLeaderReqO :=
  pbMoveLeaderReqC_ownedOk MoveLeaderRequest.wp_PbModelSizeOwned MoveLeaderRequest.wp_PbModelAppend
    MoveLeaderRequest.PbModelIsInit.wp_proof MoveLeaderRequest.PbModelIsNil.wp_proof MoveLeaderRequest.wp_PbModelUnmarshal
    MoveLeaderRequest.PbModelReset.wp_proof

/-- **`pbMoveLeaderReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbMoveLeaderReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbMoveLeaderReqC (GF := GF)) pbMoveLeaderReqO :=
  pbMarshalFailOk_of_total _ _ pbMoveLeaderReqC_codecOk_linked
    pbMoveLeaderReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.MoveLeaderRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbMoveLeaderReqC_exactOk_linked : PbExactOk (pbMoveLeaderReqC (GF := GF)) pbMoveLeaderReqO
    (fun c => (pbMoveLeaderReqC (GF := GF)).data.marshals ((pbMoveLeaderReqC (GF := GF)).data.modelOf c)) :=
  pbMoveLeaderReqC_exactOk MoveLeaderRequest.wp_PbModelSize MoveLeaderRequest.wp_PbModelSizeOwned MoveLeaderRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMoveLeaderReqC_codecOk_linked
#print axioms pbMoveLeaderReqC_ownedOk_linked
#print axioms pbMoveLeaderReqC_exactOk_linked
#print axioms pbMoveLeaderReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
