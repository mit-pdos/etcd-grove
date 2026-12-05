/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberAddResponse`, closed** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`)):
`pbMemberAddRespC_codecOk` and `pbMemberAddRespC_ownedOk` (`PbMemberAddResponseCodecOk.lean`) applied to the proofs of
`MemberAddResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Member`, in
`PbMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddResponse__PbModelReset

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
theorem MemberAddResponse.wp_PbModelSize : MemberAddResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberAddResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberAddResponse.wp_PbModelSizeOwned : MemberAddResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberAddResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberAddResponse.wp_PbModelAppend : MemberAddResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberAddResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Member.wp_PbModelSize Member.wp_PbModelAppend

open models_lab.pbcodec in
theorem MemberAddResponse.wp_PbModelUnmarshal : MemberAddResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberAddResponse.PbModelUnmarshal.wp_proof
    (MemberAddResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MemberAddResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Member.wp_PbModelDecode))

theorem MemberAddResponse.wp_PbModelClone : MemberAddResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberAddResponse.PbModelClone.wp_proof
    (MemberAddResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Member.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MemberAddResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberAddRespC_codecOk_linked : PbCodecOk (pbMemberAddRespC (GF := GF)) :=
  pbMemberAddRespC_codecOk MemberAddResponse.wp_PbModelSize MemberAddResponse.wp_PbModelAppend
    MemberAddResponse.PbModelIsInit.wp_proof MemberAddResponse.PbModelIsNil.wp_proof MemberAddResponse.wp_PbModelUnmarshal
    MemberAddResponse.wp_PbModelClone

/-- **`etcdserverpb.MemberAddResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberAddRespC_ownedOk_linked : PbOwnedOk (pbMemberAddRespC (GF := GF)) pbMemberAddRespO :=
  pbMemberAddRespC_ownedOk MemberAddResponse.wp_PbModelSizeOwned MemberAddResponse.wp_PbModelAppend
    MemberAddResponse.PbModelIsInit.wp_proof MemberAddResponse.PbModelIsNil.wp_proof MemberAddResponse.wp_PbModelUnmarshal
    MemberAddResponse.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberAddRespC_codecOk_linked
#print axioms pbMemberAddRespC_ownedOk_linked

end EtcdGrove
end Perennial
