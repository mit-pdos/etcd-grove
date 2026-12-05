/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberPromoteResponse`, closed** (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed):
`pbMemberPromoteRespC_codecOk` and `pbMemberPromoteRespC_ownedOk` (`PbMemberPromoteResponseCodecOk.lean`) applied to the proofs of
`MemberPromoteResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Member`, in
`PbMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberPromoteResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteResponse__PbModelReset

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
theorem MemberPromoteResponse.wp_PbModelSize : MemberPromoteResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberPromoteResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberPromoteResponse.wp_PbModelSizeOwned : MemberPromoteResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberPromoteResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberPromoteResponse.wp_PbModelAppend : MemberPromoteResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberPromoteResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Member.wp_PbModelSize Member.wp_PbModelAppend

open models_lab.pbcodec in
theorem MemberPromoteResponse.wp_PbModelUnmarshal : MemberPromoteResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberPromoteResponse.PbModelUnmarshal.wp_proof
    (MemberPromoteResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MemberPromoteResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Member.wp_PbModelDecode))

theorem MemberPromoteResponse.wp_PbModelClone : MemberPromoteResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberPromoteResponse.PbModelClone.wp_proof
    (MemberPromoteResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Member.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MemberPromoteResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberPromoteRespC_codecOk_linked : PbCodecOk (pbMemberPromoteRespC (GF := GF)) :=
  pbMemberPromoteRespC_codecOk MemberPromoteResponse.wp_PbModelSize MemberPromoteResponse.wp_PbModelAppend
    MemberPromoteResponse.PbModelIsInit.wp_proof MemberPromoteResponse.PbModelIsNil.wp_proof MemberPromoteResponse.wp_PbModelUnmarshal
    MemberPromoteResponse.wp_PbModelClone

/-- **`etcdserverpb.MemberPromoteResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberPromoteRespC_ownedOk_linked : PbOwnedOk (pbMemberPromoteRespC (GF := GF)) pbMemberPromoteRespO :=
  pbMemberPromoteRespC_ownedOk MemberPromoteResponse.wp_PbModelSizeOwned MemberPromoteResponse.wp_PbModelAppend
    MemberPromoteResponse.PbModelIsInit.wp_proof MemberPromoteResponse.PbModelIsNil.wp_proof MemberPromoteResponse.wp_PbModelUnmarshal
    MemberPromoteResponse.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberPromoteRespC_codecOk_linked
#print axioms pbMemberPromoteRespC_ownedOk_linked

end EtcdGrove
end Perennial
