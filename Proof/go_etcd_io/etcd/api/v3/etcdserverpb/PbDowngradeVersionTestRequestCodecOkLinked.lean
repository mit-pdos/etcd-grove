/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeVersionTestRequest`, closed** (#37 IRR step 1, 2026-12-04):
`pbDowngradeVersionTestReqC_codecOk` and `pbDowngradeVersionTestReqC_ownedOk` (`PbDowngradeVersionTestRequestCodecOk.lean`) applied to the proofs of
`DowngradeVersionTestRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DowngradeVersionTestRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeVersionTestRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequestMarshalFailOk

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

theorem DowngradeVersionTestRequest.wp_PbModelSize : DowngradeVersionTestRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeVersionTestRequest.wp_PbModelSizeOwned : DowngradeVersionTestRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeVersionTestRequest.wp_PbModelAppend : DowngradeVersionTestRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem DowngradeVersionTestRequest.wp_PbModelDecodeField : DowngradeVersionTestRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem DowngradeVersionTestRequest.wp_PbModelDecode : DowngradeVersionTestRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DowngradeVersionTestRequest.wp_PbModelDecodeField

theorem DowngradeVersionTestRequest.wp_PbModelUnmarshal : DowngradeVersionTestRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelUnmarshal.wp_proof DowngradeVersionTestRequest.wp_PbModelDecode

theorem DowngradeVersionTestRequest.wp_PbModelClone : DowngradeVersionTestRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelClone.wp_proof DowngradeVersionTestRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.DowngradeVersionTestRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDowngradeVersionTestReqC_codecOk_linked : PbCodecOk (pbDowngradeVersionTestReqC (GF := GF)) :=
  pbDowngradeVersionTestReqC_codecOk DowngradeVersionTestRequest.wp_PbModelSize DowngradeVersionTestRequest.wp_PbModelAppend
    DowngradeVersionTestRequest.PbModelIsInit.wp_proof DowngradeVersionTestRequest.PbModelIsNil.wp_proof DowngradeVersionTestRequest.wp_PbModelUnmarshal
    DowngradeVersionTestRequest.wp_PbModelClone

/-- **`etcdserverpb.DowngradeVersionTestRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDowngradeVersionTestReqC_ownedOk_linked : PbOwnedOk (pbDowngradeVersionTestReqC (GF := GF)) pbDowngradeVersionTestReqO :=
  pbDowngradeVersionTestReqC_ownedOk DowngradeVersionTestRequest.wp_PbModelSizeOwned DowngradeVersionTestRequest.wp_PbModelAppend
    DowngradeVersionTestRequest.PbModelIsInit.wp_proof DowngradeVersionTestRequest.PbModelIsNil.wp_proof DowngradeVersionTestRequest.wp_PbModelUnmarshal
    DowngradeVersionTestRequest.PbModelReset.wp_proof

theorem DowngradeVersionTestRequest.wp_PbModelAppendFail : DowngradeVersionTestRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  DowngradeVersionTestRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.DowngradeVersionTestRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbDowngradeVersionTestReqC_marshalFailOk_linked : PbMarshalFailOk (pbDowngradeVersionTestReqC (GF := GF)) pbDowngradeVersionTestReqO :=
  pbDowngradeVersionTestReqC_marshalFailOk DowngradeVersionTestRequest.wp_PbModelSize DowngradeVersionTestRequest.wp_PbModelAppendFail
    DowngradeVersionTestRequest.PbModelIsInit.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDowngradeVersionTestReqC_codecOk_linked
#print axioms pbDowngradeVersionTestReqC_ownedOk_linked
#print axioms pbDowngradeVersionTestReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
