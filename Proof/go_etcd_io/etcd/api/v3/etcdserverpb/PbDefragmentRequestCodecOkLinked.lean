/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.DefragmentRequest`, closed** (#37 S4.3, 2026-12-03):
`pbDefragReqC_codecOk` and `pbDefragReqC_ownedOk` (`PbDefragmentRequestCodecOk.lean`) applied to the proofs of
`DefragmentRequest`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`DefragmentRequest`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DefragmentRequest__PbModelReset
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

theorem DefragmentRequest.wp_PbModelSize : DefragmentRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelSize.wp_proof
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DefragmentRequest.wp_PbModelSizeOwned : DefragmentRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelSize.wp_proofOwned
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem DefragmentRequest.wp_PbModelAppend : DefragmentRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelAppend.wp_proof

theorem DefragmentRequest.wp_PbModelDecodeField : DefragmentRequest.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelDecodeField.wp_proof
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem DefragmentRequest.wp_PbModelDecode : DefragmentRequest.PbModelDecode.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp DefragmentRequest.wp_PbModelDecodeField

theorem DefragmentRequest.wp_PbModelUnmarshal : DefragmentRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelUnmarshal.wp_proof DefragmentRequest.wp_PbModelDecode

theorem DefragmentRequest.wp_PbModelClone : DefragmentRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  DefragmentRequest.PbModelClone.wp_proof DefragmentRequest.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.DefragmentRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbDefragReqC_codecOk_linked : PbCodecOk (pbDefragReqC (GF := GF)) :=
  pbDefragReqC_codecOk DefragmentRequest.wp_PbModelSize DefragmentRequest.wp_PbModelAppend
    DefragmentRequest.PbModelIsInit.wp_proof DefragmentRequest.PbModelIsNil.wp_proof DefragmentRequest.wp_PbModelUnmarshal
    DefragmentRequest.wp_PbModelClone

/-- **`etcdserverpb.DefragmentRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbDefragReqC_ownedOk_linked : PbOwnedOk (pbDefragReqC (GF := GF)) pbDefragReqO :=
  pbDefragReqC_ownedOk DefragmentRequest.wp_PbModelSizeOwned DefragmentRequest.wp_PbModelAppend
    DefragmentRequest.PbModelIsInit.wp_proof DefragmentRequest.PbModelIsNil.wp_proof DefragmentRequest.wp_PbModelUnmarshal
    DefragmentRequest.PbModelReset.wp_proof

/-- **`pbDefragReqC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbDefragReqC_marshalFailOk_linked :
    PbMarshalFailOk (pbDefragReqC (GF := GF)) pbDefragReqO :=
  pbMarshalFailOk_of_total _ _ pbDefragReqC_codecOk_linked
    pbDefragReqC_ownedOk_linked (fun _ => trivial)

/-- **`etcdserverpb.DefragmentRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbDefragReqC_exactOk_linked : PbExactOk (pbDefragReqC (GF := GF)) pbDefragReqO
    (fun c => (pbDefragReqC (GF := GF)).data.marshals ((pbDefragReqC (GF := GF)).data.modelOf c)) :=
  pbDefragReqC_exactOk DefragmentRequest.wp_PbModelSize DefragmentRequest.wp_PbModelSizeOwned DefragmentRequest.wp_PbModelAppend

end linked

-- the axioms of the checks: Lean's only
#print axioms pbDefragReqC_codecOk_linked
#print axioms pbDefragReqC_ownedOk_linked
#print axioms pbDefragReqC_exactOk_linked
#print axioms pbDefragReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
