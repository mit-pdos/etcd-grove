/-
**`PbCodecOk` and `PbOwnedOk` at `membershippb.ClusterVersionSetRequest`, closed** (#37 IRR step 1, 2026-12-04):
`pbClusterVersionSetReqC_codecOk` and `pbClusterVersionSetReqC_ownedOk` (`PbClusterVersionSetRequestCodecOk.lean`) applied to the proofs of
`ClusterVersionSetRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`ClusterVersionSetRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequestMarshalFailOk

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

theorem ClusterVersionSetRequest.wp_PbModelSize : ClusterVersionSetRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem ClusterVersionSetRequest.wp_PbModelSizeOwned : ClusterVersionSetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem ClusterVersionSetRequest.wp_PbModelAppend : ClusterVersionSetRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem ClusterVersionSetRequest.wp_PbModelDecodeField : ClusterVersionSetRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem ClusterVersionSetRequest.wp_PbModelDecode : ClusterVersionSetRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp ClusterVersionSetRequest.wp_PbModelDecodeField

theorem ClusterVersionSetRequest.wp_PbModelUnmarshal : ClusterVersionSetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelUnmarshal.wp_proof ClusterVersionSetRequest.wp_PbModelDecode

theorem ClusterVersionSetRequest.wp_PbModelClone : ClusterVersionSetRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelClone.wp_proof ClusterVersionSetRequest.PbModelMergeFrom.wp_proof

/-- **`membershippb.ClusterVersionSetRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbClusterVersionSetReqC_codecOk_linked : PbCodecOk (pbClusterVersionSetReqC (GF := GF)) :=
  pbClusterVersionSetReqC_codecOk ClusterVersionSetRequest.wp_PbModelSize ClusterVersionSetRequest.wp_PbModelAppend
    ClusterVersionSetRequest.PbModelIsInit.wp_proof ClusterVersionSetRequest.PbModelIsNil.wp_proof ClusterVersionSetRequest.wp_PbModelUnmarshal
    ClusterVersionSetRequest.wp_PbModelClone

/-- **`membershippb.ClusterVersionSetRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbClusterVersionSetReqC_ownedOk_linked : PbOwnedOk (pbClusterVersionSetReqC (GF := GF)) pbClusterVersionSetReqO :=
  pbClusterVersionSetReqC_ownedOk ClusterVersionSetRequest.wp_PbModelSizeOwned ClusterVersionSetRequest.wp_PbModelAppend
    ClusterVersionSetRequest.PbModelIsInit.wp_proof ClusterVersionSetRequest.PbModelIsNil.wp_proof ClusterVersionSetRequest.wp_PbModelUnmarshal
    ClusterVersionSetRequest.PbModelReset.wp_proof

theorem ClusterVersionSetRequest.wp_PbModelAppendFail : ClusterVersionSetRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  ClusterVersionSetRequest.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp
    models_lab.pbcodec.AppendString.wp models_lab.pbcodec.ValidString.wp

/-- **`membershippb.ClusterVersionSetRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbClusterVersionSetReqC_marshalFailOk_linked : PbMarshalFailOk (pbClusterVersionSetReqC (GF := GF)) pbClusterVersionSetReqO :=
  pbClusterVersionSetReqC_marshalFailOk ClusterVersionSetRequest.wp_PbModelSize ClusterVersionSetRequest.wp_PbModelAppendFail
    ClusterVersionSetRequest.PbModelIsInit.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbClusterVersionSetReqC_codecOk_linked
#print axioms pbClusterVersionSetReqC_ownedOk_linked
#print axioms pbClusterVersionSetReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
