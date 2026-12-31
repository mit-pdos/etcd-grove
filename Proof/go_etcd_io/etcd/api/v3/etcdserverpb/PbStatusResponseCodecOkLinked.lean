/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.StatusResponse`, closed** (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r):
`pbStatusRespC_codecOk` and `pbStatusRespC_ownedOk` (`PbStatusResponseCodecOk.lean`) applied to the proofs of
`StatusResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in
`PbPutResponseCodecOkLinked.lean`; `DowngradeInfo`, in `PbDowngradeInfoCodecOkLinked.lean`), over `models.lab`'s
`pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`). Neither rests on an axiom of
this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfoCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.StatusResponse__PbModelReset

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
theorem StatusResponse.wp_PbModelSize : StatusResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  StatusResponse.PbModelSize.wp_proof SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    DowngradeInfo.wp_PbModelSize

open models_lab.pbcodec in
theorem StatusResponse.wp_PbModelSizeOwned : StatusResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  StatusResponse.PbModelSize.wp_proofOwned SizeVarint.wp EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    DowngradeInfo.wp_PbModelSize

open models_lab.pbcodec in
theorem StatusResponse.wp_PbModelAppend : StatusResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  StatusResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp EncodeBool.wp
    ResponseHeader.wp_PbModelSize ResponseHeader.wp_PbModelAppend DowngradeInfo.wp_PbModelSize
    DowngradeInfo.wp_PbModelAppend

open models_lab.pbcodec in
theorem StatusResponse.wp_PbModelUnmarshal : StatusResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  StatusResponse.PbModelUnmarshal.wp_proof
    (StatusResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (StatusResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp ValidUTF8.wp
        ConsumeVarint.wp ResponseHeader.wp_PbModelDecode DowngradeInfo.wp_PbModelDecode))

theorem StatusResponse.wp_PbModelClone : StatusResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  StatusResponse.PbModelClone.wp_proof
    (StatusResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      DowngradeInfo.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.StatusResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbStatusRespC_codecOk_linked : PbCodecOk (pbStatusRespC (GF := GF)) :=
  pbStatusRespC_codecOk StatusResponse.wp_PbModelSize StatusResponse.wp_PbModelAppend
    StatusResponse.PbModelIsInit.wp_proof StatusResponse.PbModelIsNil.wp_proof StatusResponse.wp_PbModelUnmarshal
    StatusResponse.wp_PbModelClone

/-- **`etcdserverpb.StatusResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbStatusRespC_ownedOk_linked : PbOwnedOk (pbStatusRespC (GF := GF)) pbStatusRespO :=
  pbStatusRespC_ownedOk StatusResponse.wp_PbModelSizeOwned StatusResponse.wp_PbModelAppend
    StatusResponse.PbModelIsInit.wp_proof StatusResponse.PbModelIsNil.wp_proof StatusResponse.wp_PbModelUnmarshal
    StatusResponse.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem DowngradeInfo.wp_PbModelAppendExact : DowngradeInfo.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp EncodeBool.wp AppendString.wp ValidString.wp

open models_lab.pbcodec in
theorem StatusResponse.wp_PbModelAppendExact : StatusResponse.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  StatusResponse.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp EncodeBool.wp
    ResponseHeader.wp_PbModelSize ResponseHeader.wp_PbModelAppend DowngradeInfo.wp_PbModelSize
    DowngradeInfo.wp_PbModelAppendExact

/-- **`etcdserverpb.StatusResponse`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbStatusRespC_exactOk_linked : PbExactOk (pbStatusRespC (GF := GF)) pbStatusRespO
    (fun c => (pbStatusRespC (GF := GF)).data.marshals ((pbStatusRespC (GF := GF)).data.modelOf c)) :=
  pbStatusRespC_exactOk StatusResponse.wp_PbModelSize StatusResponse.wp_PbModelSizeOwned StatusResponse.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbStatusRespC_codecOk_linked
#print axioms pbStatusRespC_ownedOk_linked
#print axioms pbStatusRespC_exactOk_linked

end EtcdGrove
end Perennial
