/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.InternalAuthenticateRequest`, closed** (#37 IRR step 1, 2026-12-04):
`pbInternalAuthReqC_codecOk` and `pbInternalAuthReqC_ownedOk` (`PbInternalAuthenticateRequestCodecOk.lean`) applied to the proofs of
`InternalAuthenticateRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`InternalAuthenticateRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InternalAuthenticateRequest__PbModelReset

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

theorem InternalAuthenticateRequest.wp_PbModelSize : InternalAuthenticateRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem InternalAuthenticateRequest.wp_PbModelSizeOwned : InternalAuthenticateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem InternalAuthenticateRequest.wp_PbModelAppend : InternalAuthenticateRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendString.wp
    models_lab.pbcodec.ValidString.wp

theorem InternalAuthenticateRequest.wp_PbModelDecodeField : InternalAuthenticateRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeBytes.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.ValidUTF8.wp

theorem InternalAuthenticateRequest.wp_PbModelDecode : InternalAuthenticateRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp InternalAuthenticateRequest.wp_PbModelDecodeField

theorem InternalAuthenticateRequest.wp_PbModelUnmarshal : InternalAuthenticateRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelUnmarshal.wp_proof InternalAuthenticateRequest.wp_PbModelDecode

theorem InternalAuthenticateRequest.wp_PbModelClone : InternalAuthenticateRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  InternalAuthenticateRequest.PbModelClone.wp_proof InternalAuthenticateRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.InternalAuthenticateRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbInternalAuthReqC_codecOk_linked : PbCodecOk (pbInternalAuthReqC (GF := GF)) :=
  pbInternalAuthReqC_codecOk InternalAuthenticateRequest.wp_PbModelSize InternalAuthenticateRequest.wp_PbModelAppend
    InternalAuthenticateRequest.PbModelIsInit.wp_proof InternalAuthenticateRequest.PbModelIsNil.wp_proof InternalAuthenticateRequest.wp_PbModelUnmarshal
    InternalAuthenticateRequest.wp_PbModelClone

/-- **`etcdserverpb.InternalAuthenticateRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbInternalAuthReqC_ownedOk_linked : PbOwnedOk (pbInternalAuthReqC (GF := GF)) pbInternalAuthReqO :=
  pbInternalAuthReqC_ownedOk InternalAuthenticateRequest.wp_PbModelSizeOwned InternalAuthenticateRequest.wp_PbModelAppend
    InternalAuthenticateRequest.PbModelIsInit.wp_proof InternalAuthenticateRequest.PbModelIsNil.wp_proof InternalAuthenticateRequest.wp_PbModelUnmarshal
    InternalAuthenticateRequest.PbModelReset.wp_proof

end linked

-- the axioms of the checks: Lean's only
#print axioms pbInternalAuthReqC_codecOk_linked
#print axioms pbInternalAuthReqC_ownedOk_linked

end EtcdGrove
end Perennial
