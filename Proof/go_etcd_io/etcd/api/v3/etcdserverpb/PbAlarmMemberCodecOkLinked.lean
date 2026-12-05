/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AlarmMember`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbAlarmMemC_codecOk` and `pbAlarmMemC_ownedOk` (`PbAlarmMemberCodecOk.lean`) applied to the proofs of
`AlarmMember`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`AlarmMember`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMemberCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__PbModelReset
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

theorem AlarmMember.wp_PbModelSize : AlarmMember.PbModelSize.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AlarmMember.wp_PbModelSizeOwned : AlarmMember.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AlarmMember.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem AlarmMember.wp_PbModelAppend : AlarmMember.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem AlarmMember.wp_PbModelDecodeField : AlarmMember.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem AlarmMember.wp_PbModelDecode : AlarmMember.PbModelDecode.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp AlarmMember.wp_PbModelDecodeField

theorem AlarmMember.wp_PbModelUnmarshal : AlarmMember.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelUnmarshal.wp_proof AlarmMember.wp_PbModelDecode

theorem AlarmMember.wp_PbModelClone : AlarmMember.PbModelClone.spec (GF := GF) (hG := hG) :=
  AlarmMember.PbModelClone.wp_proof AlarmMember.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.AlarmMember`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAlarmMemC_codecOk_linked : PbCodecOk (pbAlarmMemC (GF := GF)) :=
  pbAlarmMemC_codecOk AlarmMember.wp_PbModelSize AlarmMember.wp_PbModelAppend
    AlarmMember.PbModelIsInit.wp_proof AlarmMember.PbModelIsNil.wp_proof AlarmMember.wp_PbModelUnmarshal
    AlarmMember.wp_PbModelClone

/-- **`etcdserverpb.AlarmMember`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAlarmMemC_ownedOk_linked : PbOwnedOk (pbAlarmMemC (GF := GF)) pbAlarmMemO :=
  pbAlarmMemC_ownedOk AlarmMember.wp_PbModelSizeOwned AlarmMember.wp_PbModelAppend
    AlarmMember.PbModelIsInit.wp_proof AlarmMember.PbModelIsNil.wp_proof AlarmMember.wp_PbModelUnmarshal
    AlarmMember.PbModelReset.wp_proof

/-- **`pbAlarmMemC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbAlarmMemC_marshalFailOk_linked :
    PbMarshalFailOk (pbAlarmMemC (GF := GF)) pbAlarmMemO :=
  pbMarshalFailOk_of_total _ _ pbAlarmMemC_codecOk_linked
    pbAlarmMemC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAlarmMemC_codecOk_linked
#print axioms pbAlarmMemC_ownedOk_linked
#print axioms pbAlarmMemC_marshalFailOk_linked

end EtcdGrove
end Perennial
