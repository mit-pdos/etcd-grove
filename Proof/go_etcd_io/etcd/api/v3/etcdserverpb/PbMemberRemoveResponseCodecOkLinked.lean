/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberRemoveResponse`, closed** (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s files with `Member` elements):
`pbMemberRemoveRespC_codecOk` and `pbMemberRemoveRespC_ownedOk` (`PbMemberRemoveResponseCodecOk.lean`) applied to the proofs of
`MemberRemoveResponse`'s generated methods and of its sub-messages' (`ResponseHeader`, linked in `PbPutResponseCodecOkLinked.lean`; `Member`, in
`PbMemberCodecOkLinked.lean`), over
`models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and `sync/atomic` (Perennial's `Link`).
Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing
imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponseCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponseCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberRemoveResponse__PbModelReset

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
theorem MemberRemoveResponse.wp_PbModelSize : MemberRemoveResponse.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberRemoveResponse.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberRemoveResponse.wp_PbModelSizeOwned : MemberRemoveResponse.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberRemoveResponse.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 ResponseHeader.wp_PbModelSize
    Member.wp_PbModelSize

open models_lab.pbcodec in
theorem MemberRemoveResponse.wp_PbModelAppend : MemberRemoveResponse.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberRemoveResponse.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp ResponseHeader.wp_PbModelSize
    ResponseHeader.wp_PbModelAppend Member.wp_PbModelSize Member.wp_PbModelAppend

open models_lab.pbcodec in
theorem MemberRemoveResponse.wp_PbModelUnmarshal : MemberRemoveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberRemoveResponse.PbModelUnmarshal.wp_proof
    (MemberRemoveResponse.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (MemberRemoveResponse.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        ResponseHeader.wp_PbModelDecode Member.wp_PbModelDecode))

theorem MemberRemoveResponse.wp_PbModelClone : MemberRemoveResponse.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberRemoveResponse.PbModelClone.wp_proof
    (MemberRemoveResponse.PbModelMergeFrom.wp_proof ResponseHeader.PbModelMergeFrom.wp_proof
      Member.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.MemberRemoveResponse`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberRemoveRespC_codecOk_linked : PbCodecOk (pbMemberRemoveRespC (GF := GF)) :=
  pbMemberRemoveRespC_codecOk MemberRemoveResponse.wp_PbModelSize MemberRemoveResponse.wp_PbModelAppend
    MemberRemoveResponse.PbModelIsInit.wp_proof MemberRemoveResponse.PbModelIsNil.wp_proof MemberRemoveResponse.wp_PbModelUnmarshal
    MemberRemoveResponse.wp_PbModelClone

/-- **`etcdserverpb.MemberRemoveResponse`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberRemoveRespC_ownedOk_linked : PbOwnedOk (pbMemberRemoveRespC (GF := GF)) pbMemberRemoveRespO :=
  pbMemberRemoveRespC_ownedOk MemberRemoveResponse.wp_PbModelSizeOwned MemberRemoveResponse.wp_PbModelAppend
    MemberRemoveResponse.PbModelIsInit.wp_proof MemberRemoveResponse.PbModelIsNil.wp_proof MemberRemoveResponse.wp_PbModelUnmarshal
    MemberRemoveResponse.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberRemoveRespC_codecOk_linked
#print axioms pbMemberRemoveRespC_ownedOk_linked

end EtcdGrove
end Perennial
