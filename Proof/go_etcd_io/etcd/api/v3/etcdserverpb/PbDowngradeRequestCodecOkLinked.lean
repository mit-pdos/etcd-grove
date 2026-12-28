/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DowngradeRequest`, closed** (#37 S4.3 batch I, 2026-12-04):
`pbDowngradeReqC_codecOk` and `pbDowngradeReqC_ownedOk` (`PbDowngradeRequestCodecOk.lean`) applied to the proofs of
`DowngradeRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DowngradeRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelReset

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

theorem DowngradeRequest.wp_PbModelSize : DowngradeRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeRequest.wp_PbModelSizeOwned : DowngradeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DowngradeRequest.wp_PbModelAppend : DowngradeRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem DowngradeRequest.wp_PbModelDecodeField : DowngradeRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem DowngradeRequest.wp_PbModelDecode : DowngradeRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DowngradeRequest.wp_PbModelDecodeField

theorem DowngradeRequest.wp_PbModelUnmarshal : DowngradeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelUnmarshal.wp_proof DowngradeRequest.wp_PbModelDecode

theorem DowngradeRequest.wp_PbModelClone : DowngradeRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelClone.wp_proof DowngradeRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.DowngradeRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDowngradeReqC_codecOk_linked : PbCodecOk (pbDowngradeReqC (GF := GF)) :=
  pbDowngradeReqC_codecOk DowngradeRequest.wp_PbModelSize DowngradeRequest.wp_PbModelAppend
    DowngradeRequest.PbModelIsInit.wp_proof DowngradeRequest.PbModelIsNil.wp_proof DowngradeRequest.wp_PbModelUnmarshal
    DowngradeRequest.wp_PbModelClone

/-- **`etcdserverpb.DowngradeRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDowngradeReqC_ownedOk_linked : PbOwnedOk (pbDowngradeReqC (GF := GF)) pbDowngradeReqO :=
  pbDowngradeReqC_ownedOk DowngradeRequest.wp_PbModelSizeOwned DowngradeRequest.wp_PbModelAppend
    DowngradeRequest.PbModelIsInit.wp_proof DowngradeRequest.PbModelIsNil.wp_proof DowngradeRequest.wp_PbModelUnmarshal
    DowngradeRequest.PbModelReset.wp_proof

theorem DowngradeRequest.wp_PbModelAppendExact : DowngradeRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  DowngradeRequest.PbModelAppend.wp_proofExact models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

/-- **`etcdserverpb.DowngradeRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDowngradeReqC_exactOk_linked : PbExactOk (pbDowngradeReqC (GF := GF)) pbDowngradeReqO
    (fun c => (pbDowngradeReqC (GF := GF)).data.marshals ((pbDowngradeReqC (GF := GF)).data.modelOf c)) :=
  pbDowngradeReqC_exactOk DowngradeRequest.wp_PbModelSize DowngradeRequest.wp_PbModelSizeOwned DowngradeRequest.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDowngradeReqC_codecOk_linked
#print axioms pbDowngradeReqC_ownedOk_linked
#print axioms pbDowngradeReqC_exactOk_linked

end EtcdGrove
end Perennial
