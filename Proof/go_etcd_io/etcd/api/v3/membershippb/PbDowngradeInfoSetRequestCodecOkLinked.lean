/-
**`PbCodecOk` and `PbOwnedOk` at `membershippb.DowngradeInfoSetRequest`, closed** (#37 IRR step 1, 2026-12-04):
`pbDowngradeInfoSetReqC_codecOk` and `pbDowngradeInfoSetReqC_ownedOk` (`PbDowngradeInfoSetRequestCodecOk.lean`) applied to the proofs of
`DowngradeInfoSetRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DowngradeInfoSetRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.membershippb.DowngradeInfoSetRequest__PbModelReset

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

theorem DowngradeInfoSetRequest.wp_PbModelSize : DowngradeInfoSetRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeInfoSetRequest.wp_PbModelSizeOwned : DowngradeInfoSetRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeInfoSetRequest.wp_PbModelAppend : DowngradeInfoSetRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp
    models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem DowngradeInfoSetRequest.wp_PbModelDecodeField : DowngradeInfoSetRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem DowngradeInfoSetRequest.wp_PbModelDecode : DowngradeInfoSetRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DowngradeInfoSetRequest.wp_PbModelDecodeField

theorem DowngradeInfoSetRequest.wp_PbModelUnmarshal : DowngradeInfoSetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelUnmarshal.wp_proof DowngradeInfoSetRequest.wp_PbModelDecode

theorem DowngradeInfoSetRequest.wp_PbModelClone : DowngradeInfoSetRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  DowngradeInfoSetRequest.PbModelClone.wp_proof DowngradeInfoSetRequest.PbModelMergeFrom.wp_proof

/-- **`membershippb.DowngradeInfoSetRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDowngradeInfoSetReqC_codecOk_linked : PbCodecOk (pbDowngradeInfoSetReqC (GF := GF)) :=
  pbDowngradeInfoSetReqC_codecOk DowngradeInfoSetRequest.wp_PbModelSize DowngradeInfoSetRequest.wp_PbModelAppend
    DowngradeInfoSetRequest.PbModelIsInit.wp_proof DowngradeInfoSetRequest.PbModelIsNil.wp_proof DowngradeInfoSetRequest.wp_PbModelUnmarshal
    DowngradeInfoSetRequest.wp_PbModelClone

/-- **`membershippb.DowngradeInfoSetRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDowngradeInfoSetReqC_ownedOk_linked : PbOwnedOk (pbDowngradeInfoSetReqC (GF := GF)) pbDowngradeInfoSetReqO :=
  pbDowngradeInfoSetReqC_ownedOk DowngradeInfoSetRequest.wp_PbModelSizeOwned DowngradeInfoSetRequest.wp_PbModelAppend
    DowngradeInfoSetRequest.PbModelIsInit.wp_proof DowngradeInfoSetRequest.PbModelIsNil.wp_proof DowngradeInfoSetRequest.wp_PbModelUnmarshal
    DowngradeInfoSetRequest.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDowngradeInfoSetReqC_codecOk_linked
#print axioms pbDowngradeInfoSetReqC_ownedOk_linked

end EtcdGrove
end Perennial
