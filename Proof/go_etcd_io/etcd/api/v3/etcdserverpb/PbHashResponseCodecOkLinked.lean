/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.HashResponse`, closed** (#37 S4.3 batch I, by the S4.1 recipe, 2026-12-04):
`pbHashRespC_codecOk` and `pbHashRespC_ownedOk` (`PbHashResponseCodecOk.lean`) applied to the proofs of
`HashResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashResponse__PbModelReset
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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem HashResponse.wp_PbModelSize : HashResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  HashResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem HashResponse.wp_PbModelSizeOwned : HashResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  HashResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem HashResponse.wp_PbModelAppend : HashResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  HashResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem HashResponse.wp_PbModelUnmarshal : HashResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  HashResponse.PbModelUnmarshal.wp_proof
    (HashResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (HashResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp))

theorem HashResponse.wp_PbModelClone : HashResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  HashResponse.PbModelClone.wp_proof
    (HashResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.HashResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbHashRespC_codecOk_linked : PbCodecOk (pbHashRespC (GF := GF)) :=
  pbHashRespC_codecOk HashResponse.wp_PbModelSize HashResponse.wp_PbModelAppend
    HashResponse.PbModelIsInit.wp_proof HashResponse.PbModelIsNil.wp_proof HashResponse.wp_PbModelUnmarshal
    HashResponse.wp_PbModelClone

/-- **`etcdserverpb.HashResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbHashRespC_ownedOk_linked : PbOwnedOk (pbHashRespC (GF := GF)) pbHashRespO :=
  pbHashRespC_ownedOk HashResponse.wp_PbModelSizeOwned HashResponse.wp_PbModelAppend
    HashResponse.PbModelIsInit.wp_proof HashResponse.PbModelIsNil.wp_proof HashResponse.wp_PbModelUnmarshal
    HashResponse.PbModelReset.wp_proof

/-- **`pbHashRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbHashRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbHashRespC (GF := GF)) pbHashRespO :=
  pbMarshalFailOk_of_total _ _ pbHashRespC_codecOk_linked
    pbHashRespC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbHashRespC_codecOk_linked
#print axioms pbHashRespC_ownedOk_linked
#print axioms pbHashRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
