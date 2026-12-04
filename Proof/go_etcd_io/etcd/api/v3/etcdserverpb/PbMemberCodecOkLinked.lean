/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.Member`, closed** (#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added):
`pbMemberC_codecOk` and `pbMemberC_ownedOk` (`PbMemberCodecOk.lean`) applied to the proofs of
`Member`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`Member`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelReset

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

theorem Member.wp_PbModelSize : Member.PbModelSize.spec (GF := GF) (hG := hG) :=
  Member.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Member.wp_PbModelSizeOwned : Member.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  Member.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Member.wp_PbModelAppend : Member.PbModelAppend.spec (GF := GF) (hG := hG) :=
  Member.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem Member.wp_PbModelDecodeField : Member.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  Member.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp
    models_lab.pbcodec.ConsumeVarint.wp

theorem Member.wp_PbModelDecode : Member.PbModelDecode.spec (GF := GF) (hG := hG) :=
  Member.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp Member.wp_PbModelDecodeField

theorem Member.wp_PbModelUnmarshal : Member.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  Member.PbModelUnmarshal.wp_proof Member.wp_PbModelDecode

theorem Member.wp_PbModelClone : Member.PbModelClone.spec (GF := GF) (hG := hG) :=
  Member.PbModelClone.wp_proof Member.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.Member`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbMemberC_codecOk_linked : PbCodecOk (pbMemberC (GF := GF)) :=
  pbMemberC_codecOk Member.wp_PbModelSize Member.wp_PbModelAppend
    Member.PbModelIsInit.wp_proof Member.PbModelIsNil.wp_proof Member.wp_PbModelUnmarshal
    Member.wp_PbModelClone

/-- **`etcdserverpb.Member`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbMemberC_ownedOk_linked : PbOwnedOk (pbMemberC (GF := GF)) pbMemberO :=
  pbMemberC_ownedOk Member.wp_PbModelSizeOwned Member.wp_PbModelAppend
    Member.PbModelIsInit.wp_proof Member.PbModelIsNil.wp_proof Member.wp_PbModelUnmarshal
    Member.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbMemberC_codecOk_linked
#print axioms pbMemberC_ownedOk_linked

end EtcdGrove
end Perennial
