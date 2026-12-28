/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeResponse`, closed** (#37 S4.3 batch D, by the S4.1 recipe, 2026-12-03):
`pbDowngradeRespC_codecOk` and `pbDowngradeRespC_ownedOk` (`PbDowngradeResponseCodecOk.lean`) applied to the proofs of
`DowngradeResponse`'s generated methods and of its sub-message's (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse__PbModelReset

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
theorem DowngradeResponse.wp_PbModelSize : DowngradeResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem DowngradeResponse.wp_PbModelSizeOwned : DowngradeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize

open models_lab.pbcodec in
theorem DowngradeResponse.wp_PbModelAppend : DowngradeResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

open models_lab.pbcodec in
theorem DowngradeResponse.wp_PbModelUnmarshal : DowngradeResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelUnmarshal.wp_proof
    (DowngradeResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (DowngradeResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode ValidUTF8.wp))

theorem DowngradeResponse.wp_PbModelClone : DowngradeResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelClone.wp_proof
    (DowngradeResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.DowngradeResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDowngradeRespC_codecOk_linked : PbCodecOk (pbDowngradeRespC (GF := GF)) :=
  pbDowngradeRespC_codecOk DowngradeResponse.wp_PbModelSize DowngradeResponse.wp_PbModelAppend
    DowngradeResponse.PbModelIsInit.wp_proof DowngradeResponse.PbModelIsNil.wp_proof DowngradeResponse.wp_PbModelUnmarshal
    DowngradeResponse.wp_PbModelClone

/-- **`etcdserverpb.DowngradeResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDowngradeRespC_ownedOk_linked : PbOwnedOk (pbDowngradeRespC (GF := GF)) pbDowngradeRespO :=
  pbDowngradeRespC_ownedOk DowngradeResponse.wp_PbModelSizeOwned DowngradeResponse.wp_PbModelAppend
    DowngradeResponse.PbModelIsInit.wp_proof DowngradeResponse.PbModelIsNil.wp_proof DowngradeResponse.wp_PbModelUnmarshal
    DowngradeResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem DowngradeResponse.wp_PbModelAppendExact : DowngradeResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  DowngradeResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend

/-- **`etcdserverpb.DowngradeResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDowngradeRespC_exactOk_linked : PbExactOk (pbDowngradeRespC (GF := GF)) pbDowngradeRespO
    (fun c => (pbDowngradeRespC (GF := GF)).data.marshals ((pbDowngradeRespC (GF := GF)).data.modelOf c)) :=
  pbDowngradeRespC_exactOk DowngradeResponse.wp_PbModelSize DowngradeResponse.wp_PbModelSizeOwned DowngradeResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDowngradeRespC_codecOk_linked
#print axioms pbDowngradeRespC_ownedOk_linked
#print axioms pbDowngradeRespC_exactOk_linked

end EtcdGrove
end Perennial
