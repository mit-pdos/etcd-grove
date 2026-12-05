/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.Compare`, closed** (#37 S4.3, 2026-12-03):
`pbCmpC_codecOk` and `pbCmpC_ownedOk` (`PbCompareCodecOk.lean`) applied to the proofs of
`Compare`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`Compare`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompareCodecOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelReset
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

theorem Compare.wp_PbModelSize : Compare.PbModelSize.spec (GF := GF) (hG := hG) :=
  Compare.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Compare.wp_PbModelSizeOwned : Compare.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  Compare.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Compare.wp_PbModelAppend : Compare.PbModelAppend.spec (GF := GF) (hG := hG) :=
  Compare.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendBytes.wp

theorem Compare.wp_PbModelDecodeField : Compare.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  Compare.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.CopyBytes.wp models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem Compare.wp_PbModelDecode : Compare.PbModelDecode.spec (GF := GF) (hG := hG) :=
  Compare.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp Compare.wp_PbModelDecodeField

theorem Compare.wp_PbModelUnmarshal : Compare.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  Compare.PbModelUnmarshal.wp_proof Compare.wp_PbModelDecode

theorem Compare.wp_PbModelClone : Compare.PbModelClone.spec (GF := GF) (hG := hG) :=
  Compare.PbModelClone.wp_proof Compare.PbModelMergeFrom.wp_proof

/-- **`etcdserverpb.Compare`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbCmpC_codecOk_linked : PbCodecOk (pbCmpC (GF := GF)) :=
  pbCmpC_codecOk Compare.wp_PbModelSize Compare.wp_PbModelAppend
    Compare.PbModelIsInit.wp_proof Compare.PbModelIsNil.wp_proof Compare.wp_PbModelUnmarshal
    Compare.wp_PbModelClone

/-- **`etcdserverpb.Compare`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbCmpC_ownedOk_linked : PbOwnedOk (pbCmpC (GF := GF)) pbCmpO :=
  pbCmpC_ownedOk Compare.wp_PbModelSizeOwned Compare.wp_PbModelAppend
    Compare.PbModelIsInit.wp_proof Compare.PbModelIsNil.wp_proof Compare.wp_PbModelUnmarshal
    Compare.PbModelReset.wp_proof

/-- **`pbCmpC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbCmpC_marshalFailOk_linked :
    PbMarshalFailOk (pbCmpC (GF := GF)) pbCmpO :=
  pbMarshalFailOk_of_total _ _ pbCmpC_codecOk_linked
    pbCmpC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbCmpC_codecOk_linked
#print axioms pbCmpC_ownedOk_linked
#print axioms pbCmpC_marshalFailOk_linked

end EtcdGrove
end Perennial
