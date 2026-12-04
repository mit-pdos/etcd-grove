/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberListResponse`, closed** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed):
`pbMemberListRespC_codecOk` and `pbMemberListRespC_ownedOk` (`PbMemberListResponseCodecOk.lean`) applied to the proofs of
`MemberListResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Member`, in
`PbMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberListResponse__PbModelReset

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
theorem MemberListResponse.wp_PbModelSize : MemberListResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberListResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberListResponse.wp_PbModelSizeOwned : MemberListResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberListResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberListResponse.wp_PbModelAppend : MemberListResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberListResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Member.wp_PbModelSize Member.wp_PbModelAppend

open models_lab.pbcodec in
theorem MemberListResponse.wp_PbModelUnmarshal : MemberListResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberListResponse.PbModelUnmarshal.wp_proof
    (MemberListResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MemberListResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Member.wp_PbModelDecode))

theorem MemberListResponse.wp_PbModelClone : MemberListResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberListResponse.PbModelClone.wp_proof
    (MemberListResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Member.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MemberListResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberListRespC_codecOk_linked : PbCodecOk (pbMemberListRespC (GF := GF)) :=
  pbMemberListRespC_codecOk MemberListResponse.wp_PbModelSize MemberListResponse.wp_PbModelAppend
    MemberListResponse.PbModelIsInit.wp_proof MemberListResponse.PbModelIsNil.wp_proof MemberListResponse.wp_PbModelUnmarshal
    MemberListResponse.wp_PbModelClone

/-- **`etcdserverpb.MemberListResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberListRespC_ownedOk_linked : PbOwnedOk (pbMemberListRespC (GF := GF)) pbMemberListRespO :=
  pbMemberListRespC_ownedOk MemberListResponse.wp_PbModelSizeOwned MemberListResponse.wp_PbModelAppend
    MemberListResponse.PbModelIsInit.wp_proof MemberListResponse.PbModelIsNil.wp_proof MemberListResponse.wp_PbModelUnmarshal
    MemberListResponse.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberListRespC_codecOk_linked
#print axioms pbMemberListRespC_ownedOk_linked

end EtcdGrove
end Perennial
