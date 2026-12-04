/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeInfo`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbDowngradeInfoC_codecOk` and `pbDowngradeInfoC_ownedOk` (`PbDowngradeInfoCodecOk.lean`) applied to the proofs of
`DowngradeInfo`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DowngradeInfo`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfoCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__PbModelReset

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

theorem DowngradeInfo.wp_PbModelSize : DowngradeInfo.PbModelSize.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeInfo.wp_PbModelSizeOwned : DowngradeInfo.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeInfo.wp_PbModelAppend : DowngradeInfo.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp
    models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem DowngradeInfo.wp_PbModelDecodeField : DowngradeInfo.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem DowngradeInfo.wp_PbModelDecode : DowngradeInfo.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DowngradeInfo.wp_PbModelDecodeField

theorem DowngradeInfo.wp_PbModelUnmarshal : DowngradeInfo.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelUnmarshal.wp_proof DowngradeInfo.wp_PbModelDecode

theorem DowngradeInfo.wp_PbModelClone : DowngradeInfo.PbModelClone.spec (GF := GF) (hG := hG) :=
  DowngradeInfo.PbModelClone.wp_proof DowngradeInfo.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.DowngradeInfo`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDowngradeInfoC_codecOk_linked : PbCodecOk (pbDowngradeInfoC (GF := GF)) :=
  pbDowngradeInfoC_codecOk DowngradeInfo.wp_PbModelSize DowngradeInfo.wp_PbModelAppend
    DowngradeInfo.PbModelIsInit.wp_proof DowngradeInfo.PbModelIsNil.wp_proof DowngradeInfo.wp_PbModelUnmarshal
    DowngradeInfo.wp_PbModelClone

/-- **`etcdserverpb.DowngradeInfo`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDowngradeInfoC_ownedOk_linked : PbOwnedOk (pbDowngradeInfoC (GF := GF)) pbDowngradeInfoO :=
  pbDowngradeInfoC_ownedOk DowngradeInfo.wp_PbModelSizeOwned DowngradeInfo.wp_PbModelAppend
    DowngradeInfo.PbModelIsInit.wp_proof DowngradeInfo.PbModelIsNil.wp_proof DowngradeInfo.wp_PbModelUnmarshal
    DowngradeInfo.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDowngradeInfoC_codecOk_linked
#print axioms pbDowngradeInfoC_ownedOk_linked

end EtcdGrove
end Perennial
