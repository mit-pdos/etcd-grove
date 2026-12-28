/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AlarmRequest`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbAlarmReqC_codecOk` and `pbAlarmReqC_ownedOk` (`PbAlarmRequestCodecOk.lean`) applied to the proofs of
`AlarmRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AlarmRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelReset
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

theorem AlarmRequest.wp_PbModelSize : AlarmRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AlarmRequest.wp_PbModelSizeOwned : AlarmRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AlarmRequest.wp_PbModelAppend : AlarmRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem AlarmRequest.wp_PbModelDecodeField : AlarmRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AlarmRequest.wp_PbModelDecode : AlarmRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AlarmRequest.wp_PbModelDecodeField

theorem AlarmRequest.wp_PbModelUnmarshal : AlarmRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelUnmarshal.wp_proof AlarmRequest.wp_PbModelDecode

theorem AlarmRequest.wp_PbModelClone : AlarmRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AlarmRequest.PbModelClone.wp_proof AlarmRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AlarmRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAlarmReqC_codecOk_linked : PbCodecOk (pbAlarmReqC (GF := GF)) :=
  pbAlarmReqC_codecOk AlarmRequest.wp_PbModelSize AlarmRequest.wp_PbModelAppend
    AlarmRequest.PbModelIsInit.wp_proof AlarmRequest.PbModelIsNil.wp_proof AlarmRequest.wp_PbModelUnmarshal
    AlarmRequest.wp_PbModelClone

/-- **`etcdserverpb.AlarmRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAlarmReqC_ownedOk_linked : PbOwnedOk (pbAlarmReqC (GF := GF)) pbAlarmReqO :=
  pbAlarmReqC_ownedOk AlarmRequest.wp_PbModelSizeOwned AlarmRequest.wp_PbModelAppend
    AlarmRequest.PbModelIsInit.wp_proof AlarmRequest.PbModelIsNil.wp_proof AlarmRequest.wp_PbModelUnmarshal
    AlarmRequest.PbModelReset.wp_proof

/-- **`pbAlarmReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAlarmReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbAlarmReqC (GF := GF)) pbAlarmReqO :=
  pbMarshalFailOk_of_total _ _ pbAlarmReqC_codecOk_linked
    pbAlarmReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.AlarmRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAlarmReqC_exactOk_linked : PbExactOk (pbAlarmReqC (GF := GF)) pbAlarmReqO
    (fun c => (pbAlarmReqC (GF := GF)).data.marshals ((pbAlarmReqC (GF := GF)).data.modelOf c)) :=
  pbAlarmReqC_exactOk AlarmRequest.wp_PbModelSize AlarmRequest.wp_PbModelSizeOwned AlarmRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAlarmReqC_codecOk_linked
#print axioms pbAlarmReqC_ownedOk_linked
#print axioms pbAlarmReqC_exactOk_linked
#print axioms pbAlarmReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
