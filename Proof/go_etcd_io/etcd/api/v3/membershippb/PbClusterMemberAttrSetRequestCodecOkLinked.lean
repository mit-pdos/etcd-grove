/-
**`PbCodecOk` and `PbOwnedOk` at `membershippb.ClusterMemberAttrSetRequest`, closed** (#37 IRR step 1,
2026-12-04): `pbClusterMemberAttrSetReqC_codecOk` and `pbClusterMemberAttrSetReqC_ownedOk` (`PbClusterMemberAttrSetRequestCodecOk.lean`) applied
to the proofs of `ClusterMemberAttrSetRequest`'s generated methods and of its sub-message's (`membershippb.Attributes`, linked
in `PbAttributesCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A
linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterMemberAttrSetRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributesCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelReset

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
theorem ClusterMemberAttrSetRequest.wp_PbModelSize : ClusterMemberAttrSetRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  ClusterMemberAttrSetRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Attributes.wp_PbModelSize

open models_lab.pbcodec in
theorem ClusterMemberAttrSetRequest.wp_PbModelSizeOwned : ClusterMemberAttrSetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  ClusterMemberAttrSetRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Attributes.wp_PbModelSize

open models_lab.pbcodec in
theorem ClusterMemberAttrSetRequest.wp_PbModelAppend : ClusterMemberAttrSetRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  ClusterMemberAttrSetRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp
    Attributes.wp_PbModelSize
    Attributes.wp_PbModelAppend

open models_lab.pbcodec in
theorem ClusterMemberAttrSetRequest.wp_PbModelUnmarshal : ClusterMemberAttrSetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  ClusterMemberAttrSetRequest.PbModelUnmarshal.wp_proof
    (ClusterMemberAttrSetRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (ClusterMemberAttrSetRequest.PbModelDecodeField.wp_proof ConsumeVarint.wp ConsumeBytes.wp SkipField.wp
        AppendTag.wp Attributes.wp_PbModelDecode))

theorem ClusterMemberAttrSetRequest.wp_PbModelClone : ClusterMemberAttrSetRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  ClusterMemberAttrSetRequest.PbModelClone.wp_proof
    (ClusterMemberAttrSetRequest.PbModelMergeFrom.wp_proof Attributes.PbModelMergeFrom.wp_proof)

/-- **`membershippb.ClusterMemberAttrSetRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbClusterMemberAttrSetReqC_codecOk_linked : PbCodecOk (pbClusterMemberAttrSetReqC (GF := GF)) :=
  pbClusterMemberAttrSetReqC_codecOk ClusterMemberAttrSetRequest.wp_PbModelSize ClusterMemberAttrSetRequest.wp_PbModelAppend
    ClusterMemberAttrSetRequest.PbModelIsInit.wp_proof ClusterMemberAttrSetRequest.PbModelIsNil.wp_proof ClusterMemberAttrSetRequest.wp_PbModelUnmarshal
    ClusterMemberAttrSetRequest.wp_PbModelClone

/-- **`membershippb.ClusterMemberAttrSetRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbClusterMemberAttrSetReqC_ownedOk_linked : PbOwnedOk (pbClusterMemberAttrSetReqC (GF := GF)) pbClusterMemberAttrSetReqO :=
  pbClusterMemberAttrSetReqC_ownedOk ClusterMemberAttrSetRequest.wp_PbModelSizeOwned ClusterMemberAttrSetRequest.wp_PbModelAppend
    ClusterMemberAttrSetRequest.PbModelIsInit.wp_proof ClusterMemberAttrSetRequest.PbModelIsNil.wp_proof ClusterMemberAttrSetRequest.wp_PbModelUnmarshal
    ClusterMemberAttrSetRequest.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbClusterMemberAttrSetReqC_codecOk_linked
#print axioms pbClusterMemberAttrSetReqC_ownedOk_linked

end EtcdGrove
end Perennial
