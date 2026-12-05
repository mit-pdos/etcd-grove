/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberAddRequest`, closed** (#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`):
`pbMemberAddReqC_codecOk` and `pbMemberAddReqC_ownedOk` (`PbMemberAddRequestCodecOk.lean`) applied to the proofs of
`MemberAddRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MemberAddRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelReset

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

theorem MemberAddRequest.wp_PbModelSize : MemberAddRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberAddRequest.wp_PbModelSizeOwned : MemberAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberAddRequest.wp_PbModelAppend : MemberAddRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem MemberAddRequest.wp_PbModelDecodeField : MemberAddRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp
    models_lab.pbcodec.ConsumeVarint.wp

theorem MemberAddRequest.wp_PbModelDecode : MemberAddRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MemberAddRequest.wp_PbModelDecodeField

theorem MemberAddRequest.wp_PbModelUnmarshal : MemberAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelUnmarshal.wp_proof MemberAddRequest.wp_PbModelDecode

theorem MemberAddRequest.wp_PbModelClone : MemberAddRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberAddRequest.PbModelClone.wp_proof MemberAddRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MemberAddRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberAddReqC_codecOk_linked : PbCodecOk (pbMemberAddReqC (GF := GF)) :=
  pbMemberAddReqC_codecOk MemberAddRequest.wp_PbModelSize MemberAddRequest.wp_PbModelAppend
    MemberAddRequest.PbModelIsInit.wp_proof MemberAddRequest.PbModelIsNil.wp_proof MemberAddRequest.wp_PbModelUnmarshal
    MemberAddRequest.wp_PbModelClone

/-- **`etcdserverpb.MemberAddRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberAddReqC_ownedOk_linked : PbOwnedOk (pbMemberAddReqC (GF := GF)) pbMemberAddReqO :=
  pbMemberAddReqC_ownedOk MemberAddRequest.wp_PbModelSizeOwned MemberAddRequest.wp_PbModelAppend
    MemberAddRequest.PbModelIsInit.wp_proof MemberAddRequest.PbModelIsNil.wp_proof MemberAddRequest.wp_PbModelUnmarshal
    MemberAddRequest.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberAddReqC_codecOk_linked
#print axioms pbMemberAddReqC_ownedOk_linked

end EtcdGrove
end Perennial
