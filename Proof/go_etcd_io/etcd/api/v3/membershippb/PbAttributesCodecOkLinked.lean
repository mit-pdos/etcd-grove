/-
**`PbCodecOk` and `PbOwnedOk` at `membershippb.Attributes`, closed** (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files
without `ID`, `ClientURLs` and `IsLearner`):
`pbAttrsC_codecOk` and `pbAttrsC_ownedOk` (`PbAttributesCodecOk.lean`) applied to the proofs of
`Attributes`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`Attributes`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributesCodecOk
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelReset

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

theorem Attributes.wp_PbModelSize : Attributes.PbModelSize.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Attributes.wp_PbModelSizeOwned : Attributes.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  Attributes.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Attributes.wp_PbModelAppend : Attributes.PbModelAppend.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem Attributes.wp_PbModelDecodeField : Attributes.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem Attributes.wp_PbModelDecode : Attributes.PbModelDecode.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp Attributes.wp_PbModelDecodeField

theorem Attributes.wp_PbModelUnmarshal : Attributes.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelUnmarshal.wp_proof Attributes.wp_PbModelDecode

theorem Attributes.wp_PbModelClone : Attributes.PbModelClone.spec (GF := GF) (hG := hG) :=
  Attributes.PbModelClone.wp_proof Attributes.PbModelMergeFrom.wp_proof

/-- **`membershippb.Attributes`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAttrsC_codecOk_linked : PbCodecOk (pbAttrsC (GF := GF)) :=
  pbAttrsC_codecOk Attributes.wp_PbModelSize Attributes.wp_PbModelAppend
    Attributes.PbModelIsInit.wp_proof Attributes.PbModelIsNil.wp_proof Attributes.wp_PbModelUnmarshal
    Attributes.wp_PbModelClone

/-- **`membershippb.Attributes`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAttrsC_ownedOk_linked : PbOwnedOk (pbAttrsC (GF := GF)) pbAttrsO :=
  pbAttrsC_ownedOk Attributes.wp_PbModelSizeOwned Attributes.wp_PbModelAppend
    Attributes.PbModelIsInit.wp_proof Attributes.PbModelIsNil.wp_proof Attributes.wp_PbModelUnmarshal
    Attributes.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAttrsC_codecOk_linked
#print axioms pbAttrsC_ownedOk_linked

end EtcdGrove
end Perennial
