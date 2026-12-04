/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.RequestHeader`, closed** (#37 IRR step 1, 2026-12-04):
`pbReqHeaderC_codecOk` and `pbReqHeaderC_ownedOk` (`PbRequestHeaderCodecOk.lean`) applied to the proofs of
`RequestHeader`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`RequestHeader`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeaderCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.RequestHeader__PbModelReset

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

theorem RequestHeader.wp_PbModelSize : RequestHeader.PbModelSize.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem RequestHeader.wp_PbModelSizeOwned : RequestHeader.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  RequestHeader.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem RequestHeader.wp_PbModelAppend : RequestHeader.PbModelAppend.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp
    models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem RequestHeader.wp_PbModelDecodeField : RequestHeader.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem RequestHeader.wp_PbModelDecode : RequestHeader.PbModelDecode.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp RequestHeader.wp_PbModelDecodeField

theorem RequestHeader.wp_PbModelUnmarshal : RequestHeader.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelUnmarshal.wp_proof RequestHeader.wp_PbModelDecode

theorem RequestHeader.wp_PbModelClone : RequestHeader.PbModelClone.spec (GF := GF) (hG := hG) :=
  RequestHeader.PbModelClone.wp_proof RequestHeader.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.RequestHeader`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbReqHeaderC_codecOk_linked : PbCodecOk (pbReqHeaderC (GF := GF)) :=
  pbReqHeaderC_codecOk RequestHeader.wp_PbModelSize RequestHeader.wp_PbModelAppend
    RequestHeader.PbModelIsInit.wp_proof RequestHeader.PbModelIsNil.wp_proof RequestHeader.wp_PbModelUnmarshal
    RequestHeader.wp_PbModelClone

/-- **`etcdserverpb.RequestHeader`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbReqHeaderC_ownedOk_linked : PbOwnedOk (pbReqHeaderC (GF := GF)) pbReqHeaderO :=
  pbReqHeaderC_ownedOk RequestHeader.wp_PbModelSizeOwned RequestHeader.wp_PbModelAppend
    RequestHeader.PbModelIsInit.wp_proof RequestHeader.PbModelIsNil.wp_proof RequestHeader.wp_PbModelUnmarshal
    RequestHeader.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbReqHeaderC_codecOk_linked
#print axioms pbReqHeaderC_ownedOk_linked

end EtcdGrove
end Perennial
