/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberUpdateResponse`, closed** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed):
`pbMemberUpdRespC_codecOk` and `pbMemberUpdRespC_ownedOk` (`PbMemberUpdateResponseCodecOk.lean`) applied to the proofs of
`MemberUpdateResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Member`, in
`PbMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateResponse__PbModelReset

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
theorem MemberUpdateResponse.wp_PbModelSize : MemberUpdateResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberUpdateResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberUpdateResponse.wp_PbModelSizeOwned : MemberUpdateResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberUpdateResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberUpdateResponse.wp_PbModelAppend : MemberUpdateResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberUpdateResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Member.wp_PbModelSize Member.wp_PbModelAppend

open models_lab.pbcodec in
theorem MemberUpdateResponse.wp_PbModelUnmarshal : MemberUpdateResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberUpdateResponse.PbModelUnmarshal.wp_proof
    (MemberUpdateResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MemberUpdateResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Member.wp_PbModelDecode))

theorem MemberUpdateResponse.wp_PbModelClone : MemberUpdateResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberUpdateResponse.PbModelClone.wp_proof
    (MemberUpdateResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Member.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MemberUpdateResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberUpdRespC_codecOk_linked : PbCodecOk (pbMemberUpdRespC (GF := GF)) :=
  pbMemberUpdRespC_codecOk MemberUpdateResponse.wp_PbModelSize MemberUpdateResponse.wp_PbModelAppend
    MemberUpdateResponse.PbModelIsInit.wp_proof MemberUpdateResponse.PbModelIsNil.wp_proof MemberUpdateResponse.wp_PbModelUnmarshal
    MemberUpdateResponse.wp_PbModelClone

/-- **`etcdserverpb.MemberUpdateResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberUpdRespC_ownedOk_linked : PbOwnedOk (pbMemberUpdRespC (GF := GF)) pbMemberUpdRespO :=
  pbMemberUpdRespC_ownedOk MemberUpdateResponse.wp_PbModelSizeOwned MemberUpdateResponse.wp_PbModelAppend
    MemberUpdateResponse.PbModelIsInit.wp_proof MemberUpdateResponse.PbModelIsNil.wp_proof MemberUpdateResponse.wp_PbModelUnmarshal
    MemberUpdateResponse.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberUpdRespC_codecOk_linked
#print axioms pbMemberUpdRespC_ownedOk_linked

end EtcdGrove
end Perennial
