/-
(Lease timing S5, 2026-12-06, #90: written from `MemberRemoveRequest`'s file by renaming: the fork's new `LeasePrimaryRequest` has the same Go code, one `uint64` field numbered 1.)
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeasePrimaryRequest`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbLeasePrimaryReqC_codecOk` and `pbLeasePrimaryReqC_ownedOk` (`PbLeasePrimaryRequestCodecOk.lean`) applied to the proofs of
`LeasePrimaryRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`LeasePrimaryRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeasePrimaryRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeasePrimaryRequest__PbModelReset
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

theorem LeasePrimaryRequest.wp_PbModelSize : LeasePrimaryRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeasePrimaryRequest.wp_PbModelSizeOwned : LeasePrimaryRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem LeasePrimaryRequest.wp_PbModelAppend : LeasePrimaryRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp

theorem LeasePrimaryRequest.wp_PbModelDecodeField : LeasePrimaryRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem LeasePrimaryRequest.wp_PbModelDecode : LeasePrimaryRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp LeasePrimaryRequest.wp_PbModelDecodeField

theorem LeasePrimaryRequest.wp_PbModelUnmarshal : LeasePrimaryRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelUnmarshal.wp_proof LeasePrimaryRequest.wp_PbModelDecode

theorem LeasePrimaryRequest.wp_PbModelClone : LeasePrimaryRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeasePrimaryRequest.PbModelClone.wp_proof LeasePrimaryRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.LeasePrimaryRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeasePrimaryReqC_codecOk_linked : PbCodecOk (pbLeasePrimaryReqC (GF := GF)) :=
  pbLeasePrimaryReqC_codecOk LeasePrimaryRequest.wp_PbModelSize LeasePrimaryRequest.wp_PbModelAppend
    LeasePrimaryRequest.PbModelIsInit.wp_proof LeasePrimaryRequest.PbModelIsNil.wp_proof LeasePrimaryRequest.wp_PbModelUnmarshal
    LeasePrimaryRequest.wp_PbModelClone

/-- **`etcdserverpb.LeasePrimaryRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeasePrimaryReqC_ownedOk_linked : PbOwnedOk (pbLeasePrimaryReqC (GF := GF)) pbLeasePrimaryReqO :=
  pbLeasePrimaryReqC_ownedOk LeasePrimaryRequest.wp_PbModelSizeOwned LeasePrimaryRequest.wp_PbModelAppend
    LeasePrimaryRequest.PbModelIsInit.wp_proof LeasePrimaryRequest.PbModelIsNil.wp_proof LeasePrimaryRequest.wp_PbModelUnmarshal
    LeasePrimaryRequest.PbModelReset.wp_proof

/-- **`pbLeasePrimaryReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbLeasePrimaryReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbLeasePrimaryReqC (GF := GF)) pbLeasePrimaryReqO :=
  pbMarshalFailOk_of_total _ _ pbLeasePrimaryReqC_codecOk_linked
    pbLeasePrimaryReqC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeasePrimaryReqC_codecOk_linked
#print axioms pbLeasePrimaryReqC_ownedOk_linked
#print axioms pbLeasePrimaryReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
