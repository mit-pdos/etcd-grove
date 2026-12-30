/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.LeaseGrantResponse`, closed** (#37 S4.3 batch B, by the S4.1 recipe, 2026-12-03):
`pbLeaseGrantRespC_codecOk` and `pbLeaseGrantRespC_ownedOk` (`PbLeaseGrantResponseCodecOk.lean`) applied to the proofs of
`LeaseGrantResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseGrantResponse__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponseMarshalFailOk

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
theorem LeaseGrantResponse.wp_PbModelSize : LeaseGrantResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseGrantResponse.wp_PbModelSizeOwned : LeaseGrantResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem LeaseGrantResponse.wp_PbModelAppend : LeaseGrantResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem LeaseGrantResponse.wp_PbModelUnmarshal : LeaseGrantResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelUnmarshal.wp_proof
    (LeaseGrantResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (LeaseGrantResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ConsumeVarint.wp ValidUTF8.wp))

theorem LeaseGrantResponse.wp_PbModelClone : LeaseGrantResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelClone.wp_proof
    (LeaseGrantResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.LeaseGrantResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbLeaseGrantRespC_codecOk_linked : PbCodecOk (pbLeaseGrantRespC (GF := GF)) :=
  pbLeaseGrantRespC_codecOk LeaseGrantResponse.wp_PbModelSize LeaseGrantResponse.wp_PbModelAppend
    LeaseGrantResponse.PbModelIsInit.wp_proof LeaseGrantResponse.PbModelIsNil.wp_proof LeaseGrantResponse.wp_PbModelUnmarshal
    LeaseGrantResponse.wp_PbModelClone

/-- **`etcdserverpb.LeaseGrantResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbLeaseGrantRespC_ownedOk_linked : PbOwnedOk (pbLeaseGrantRespC (GF := GF)) pbLeaseGrantRespO :=
  pbLeaseGrantRespC_ownedOk LeaseGrantResponse.wp_PbModelSizeOwned LeaseGrantResponse.wp_PbModelAppend
    LeaseGrantResponse.PbModelIsInit.wp_proof LeaseGrantResponse.PbModelIsNil.wp_proof LeaseGrantResponse.wp_PbModelUnmarshal
    LeaseGrantResponse.PbModelReset.wp_proof

theorem LeaseGrantResponse.wp_PbModelAppendFail : LeaseGrantResponse.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelAppend.wp_proofFail models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.LeaseGrantResponse`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbLeaseGrantRespC_marshalFailOk_linked : PbMarshalFailOk (pbLeaseGrantRespC (GF := GF)) pbLeaseGrantRespO :=
  pbLeaseGrantRespC_marshalFailOk LeaseGrantResponse.wp_PbModelSize LeaseGrantResponse.wp_PbModelAppendFail
    LeaseGrantResponse.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem LeaseGrantResponse.wp_PbModelAppendExact : LeaseGrantResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  LeaseGrantResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.LeaseGrantResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbLeaseGrantRespC_exactOk_linked : PbExactOk (pbLeaseGrantRespC (GF := GF)) pbLeaseGrantRespO
    (fun c => (pbLeaseGrantRespC (GF := GF)).data.marshals ((pbLeaseGrantRespC (GF := GF)).data.modelOf c)) :=
  pbLeaseGrantRespC_exactOk LeaseGrantResponse.wp_PbModelSize LeaseGrantResponse.wp_PbModelSizeOwned LeaseGrantResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbLeaseGrantRespC_codecOk_linked
#print axioms pbLeaseGrantRespC_ownedOk_linked
#print axioms pbLeaseGrantRespC_exactOk_linked
#print axioms pbLeaseGrantRespC_marshalFailOk_linked

end EtcdGrove
end Perennial
