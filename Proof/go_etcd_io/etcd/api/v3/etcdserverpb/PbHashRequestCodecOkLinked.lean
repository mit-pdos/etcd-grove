/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.HashRequest`, closed** (#37 S4.3, 2026-12-03):
`pbHashReqC_codecOk` and `pbHashReqC_ownedOk` (`PbHashRequestCodecOk.lean`) applied to the proofs of
`HashRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`HashRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.HashRequest__PbModelReset
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailTotal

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

theorem HashRequest.wp_PbModelSize : HashRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem HashRequest.wp_PbModelSizeOwned : HashRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  HashRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem HashRequest.wp_PbModelAppend : HashRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelAppend.wp_proof

theorem HashRequest.wp_PbModelDecodeField : HashRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem HashRequest.wp_PbModelDecode : HashRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp HashRequest.wp_PbModelDecodeField

theorem HashRequest.wp_PbModelUnmarshal : HashRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelUnmarshal.wp_proof HashRequest.wp_PbModelDecode

theorem HashRequest.wp_PbModelClone : HashRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  HashRequest.PbModelClone.wp_proof HashRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.HashRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbHashReqC_codecOk_linked : PbCodecOk (pbHashReqC (GF := GF)) :=
  pbHashReqC_codecOk HashRequest.wp_PbModelSize HashRequest.wp_PbModelAppend
    HashRequest.PbModelIsInit.wp_proof HashRequest.PbModelIsNil.wp_proof HashRequest.wp_PbModelUnmarshal
    HashRequest.wp_PbModelClone

/-- **`etcdserverpb.HashRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbHashReqC_ownedOk_linked : PbOwnedOk (pbHashReqC (GF := GF)) pbHashReqO :=
  pbHashReqC_ownedOk HashRequest.wp_PbModelSizeOwned HashRequest.wp_PbModelAppend
    HashRequest.PbModelIsInit.wp_proof HashRequest.PbModelIsNil.wp_proof HashRequest.wp_PbModelUnmarshal
    HashRequest.PbModelReset.wp_proof

/-- **`pbHashReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbHashReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbHashReqC (GF := GF)) pbHashReqO :=
  pbMarshalFailOk_of_total _ _ pbHashReqC_codecOk_linked
    pbHashReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.HashRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbHashReqC_exactOk_linked : PbExactOk (pbHashReqC (GF := GF)) pbHashReqO
    (fun c => (pbHashReqC (GF := GF)).data.marshals ((pbHashReqC (GF := GF)).data.modelOf c)) :=
  pbHashReqC_exactOk HashRequest.wp_PbModelSize HashRequest.wp_PbModelSizeOwned HashRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbHashReqC_codecOk_linked
#print axioms pbHashReqC_ownedOk_linked
#print axioms pbHashReqC_exactOk_linked
#print axioms pbHashReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
