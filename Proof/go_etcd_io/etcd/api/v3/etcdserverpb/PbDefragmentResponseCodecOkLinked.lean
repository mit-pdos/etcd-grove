/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DefragmentResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbDefragRespC_codecOk` and `pbDefragRespC_ownedOk` (`PbDefragmentResponseCodecOk.lean`) applied to the proofs of
`DefragmentResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentResponse__PbModelReset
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
theorem DefragmentResponse.wp_PbModelSize : DefragmentResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem DefragmentResponse.wp_PbModelSizeOwned : DefragmentResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem DefragmentResponse.wp_PbModelAppend : DefragmentResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem DefragmentResponse.wp_PbModelUnmarshal : DefragmentResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelUnmarshal.wp_proof
    (DefragmentResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DefragmentResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode))

theorem DefragmentResponse.wp_PbModelClone : DefragmentResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelClone.wp_proof
    (DefragmentResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.DefragmentResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDefragRespC_codecOk_linked : PbCodecOk (pbDefragRespC (GF := GF)) :=
  pbDefragRespC_codecOk DefragmentResponse.wp_PbModelSize DefragmentResponse.wp_PbModelAppend
    DefragmentResponse.PbModelIsInit.wp_proof DefragmentResponse.PbModelIsNil.wp_proof DefragmentResponse.wp_PbModelUnmarshal
    DefragmentResponse.wp_PbModelClone

/-- **`etcdserverpb.DefragmentResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDefragRespC_ownedOk_linked : PbOwnedOk (pbDefragRespC (GF := GF)) pbDefragRespO :=
  pbDefragRespC_ownedOk DefragmentResponse.wp_PbModelSizeOwned DefragmentResponse.wp_PbModelAppend
    DefragmentResponse.PbModelIsInit.wp_proof DefragmentResponse.PbModelIsNil.wp_proof DefragmentResponse.wp_PbModelUnmarshal
    DefragmentResponse.PbModelReset.wp_proof

/-- **`pbDefragRespC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbDefragRespC_marshalFailOk_linked :
    PbMarshalFailOk (pbDefragRespC (GF := GF)) pbDefragRespO :=
  pbMarshalFailOk_of_total _ _ pbDefragRespC_codecOk_linked
    pbDefragRespC_ownedOk_linked (fun _ => trivial)

open models_lab.pbcodec in
theorem DefragmentResponse.wp_PbModelAppendExact : DefragmentResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  DefragmentResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.DefragmentResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDefragRespC_exactOk_linked : PbExactOk (pbDefragRespC (GF := GF)) pbDefragRespO
    (fun c => (pbDefragRespC (GF := GF)).data.marshals ((pbDefragRespC (GF := GF)).data.modelOf c)) :=
  pbDefragRespC_exactOk DefragmentResponse.wp_PbModelSize DefragmentResponse.wp_PbModelSizeOwned DefragmentResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDefragRespC_codecOk_linked
#print axioms pbDefragRespC_ownedOk_linked
#print axioms pbDefragRespC_exactOk_linked
#print axioms pbDefragRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
