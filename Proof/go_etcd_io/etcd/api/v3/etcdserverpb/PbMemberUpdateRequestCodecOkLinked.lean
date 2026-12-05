/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.MemberUpdateRequest`, closed** (#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed):
`pbMemberUpdReqC_codecOk` and `pbMemberUpdReqC_ownedOk` (`PbMemberUpdateRequestCodecOk.lean`) applied to the proofs of
`MemberUpdateRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`MemberUpdateRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelReset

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

theorem MemberUpdateRequest.wp_PbModelSize : MemberUpdateRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberUpdateRequest.wp_PbModelSizeOwned : MemberUpdateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem MemberUpdateRequest.wp_PbModelAppend : MemberUpdateRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp

theorem MemberUpdateRequest.wp_PbModelDecodeField : MemberUpdateRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp
    models_lab.pbcodec.ConsumeVarint.wp

theorem MemberUpdateRequest.wp_PbModelDecode : MemberUpdateRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp MemberUpdateRequest.wp_PbModelDecodeField

theorem MemberUpdateRequest.wp_PbModelUnmarshal : MemberUpdateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelUnmarshal.wp_proof MemberUpdateRequest.wp_PbModelDecode

theorem MemberUpdateRequest.wp_PbModelClone : MemberUpdateRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  MemberUpdateRequest.PbModelClone.wp_proof MemberUpdateRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.MemberUpdateRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberUpdReqC_codecOk_linked : PbCodecOk (pbMemberUpdReqC (GF := GF)) :=
  pbMemberUpdReqC_codecOk MemberUpdateRequest.wp_PbModelSize MemberUpdateRequest.wp_PbModelAppend
    MemberUpdateRequest.PbModelIsInit.wp_proof MemberUpdateRequest.PbModelIsNil.wp_proof MemberUpdateRequest.wp_PbModelUnmarshal
    MemberUpdateRequest.wp_PbModelClone

/-- **`etcdserverpb.MemberUpdateRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberUpdReqC_ownedOk_linked : PbOwnedOk (pbMemberUpdReqC (GF := GF)) pbMemberUpdReqO :=
  pbMemberUpdReqC_ownedOk MemberUpdateRequest.wp_PbModelSizeOwned MemberUpdateRequest.wp_PbModelAppend
    MemberUpdateRequest.PbModelIsInit.wp_proof MemberUpdateRequest.PbModelIsNil.wp_proof MemberUpdateRequest.wp_PbModelUnmarshal
    MemberUpdateRequest.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberUpdReqC_codecOk_linked
#print axioms pbMemberUpdReqC_ownedOk_linked

end EtcdGrove
end Perennial
