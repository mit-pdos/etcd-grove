/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AlarmResponse`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbAlarmRespC_codecOk` and `pbAlarmRespC_ownedOk` (`PbAlarmResponseCodecOk.lean`) applied to the proofs of
`AlarmResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `AlarmMember`, in
`PbAlarmMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmResponse__PbModelReset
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

open models_lab.pbcodec in
theorem AlarmResponse.wp_PbModelSize : AlarmResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    AlarmMember.wp_PbModelSize

open models_lab.pbcodec in
theorem AlarmResponse.wp_PbModelSizeOwned : AlarmResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    AlarmMember.wp_PbModelSize

open models_lab.pbcodec in
theorem AlarmResponse.wp_PbModelAppend : AlarmResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend AlarmMember.wp_PbModelSize AlarmMember.wp_PbModelAppend

open models_lab.pbcodec in
theorem AlarmResponse.wp_PbModelUnmarshal : AlarmResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelUnmarshal.wp_proof
    (AlarmResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AlarmResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode AlarmMember.wp_PbModelDecode))

theorem AlarmResponse.wp_PbModelClone : AlarmResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelClone.wp_proof
    (AlarmResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      AlarmMember.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AlarmResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAlarmRespC_codecOk_linked : PbCodecOk (pbAlarmRespC (GF := GF)) :=
  pbAlarmRespC_codecOk AlarmResponse.wp_PbModelSize AlarmResponse.wp_PbModelAppend
    AlarmResponse.PbModelIsInit.wp_proof AlarmResponse.PbModelIsNil.wp_proof AlarmResponse.wp_PbModelUnmarshal
    AlarmResponse.wp_PbModelClone

/-- **`etcdserverpb.AlarmResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAlarmRespC_ownedOk_linked : PbOwnedOk (pbAlarmRespC (GF := GF)) pbAlarmRespO :=
  pbAlarmRespC_ownedOk AlarmResponse.wp_PbModelSizeOwned AlarmResponse.wp_PbModelAppend
    AlarmResponse.PbModelIsInit.wp_proof AlarmResponse.PbModelIsNil.wp_proof AlarmResponse.wp_PbModelUnmarshal
    AlarmResponse.PbModelReset.wp_proof

/-- **`pbAlarmRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAlarmRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbAlarmRespC (GF := GF)) pbAlarmRespO :=
  pbMarshalFailOk_of_total _ _ pbAlarmRespC_codecOk_linked
    pbAlarmRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem AlarmResponse.wp_PbModelAppendExact : AlarmResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AlarmResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend AlarmMember.wp_PbModelSize AlarmMember.wp_PbModelAppend

/-- **`etcdserverpb.AlarmResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAlarmRespC_exactOk_linked : PbExactOk (pbAlarmRespC (GF := GF)) pbAlarmRespO
    (fun c => (pbAlarmRespC (GF := GF)).data.marshals ((pbAlarmRespC (GF := GF)).data.modelOf c)) :=
  pbAlarmRespC_exactOk AlarmResponse.wp_PbModelSize AlarmResponse.wp_PbModelSizeOwned AlarmResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAlarmRespC_codecOk_linked
#print axioms pbAlarmRespC_ownedOk_linked
#print axioms pbAlarmRespC_exactOk_linked
#print axioms pbAlarmRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
