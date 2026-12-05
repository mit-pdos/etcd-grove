/-
**`PbCodecOk` and `PbOwnedOk` at `authpb.Permission`, closed** (#37 S4.3 batch H, 2026-12-04):
`pbPermC_codecOk` and `pbPermC_ownedOk` (`PbPermissionCodecOk.lean`) applied to the proofs of
`Permission`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`Permission`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionCodecOk
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.authpb.Permission__PbModelReset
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

theorem Permission.wp_PbModelSize : Permission.PbModelSize.spec (GF := GF) (hG := hG) :=
  Permission.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Permission.wp_PbModelSizeOwned : Permission.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  Permission.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem Permission.wp_PbModelAppend : Permission.PbModelAppend.spec (GF := GF) (hG := hG) :=
  Permission.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.AppendBytes.wp

theorem Permission.wp_PbModelDecodeField : Permission.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  Permission.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.ConsumeBytes.wp models_lab.pbcodec.CopyBytesOrNil.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem Permission.wp_PbModelDecode : Permission.PbModelDecode.spec (GF := GF) (hG := hG) :=
  Permission.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp Permission.wp_PbModelDecodeField

theorem Permission.wp_PbModelUnmarshal : Permission.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  Permission.PbModelUnmarshal.wp_proof Permission.wp_PbModelDecode

theorem Permission.wp_PbModelClone : Permission.PbModelClone.spec (GF := GF) (hG := hG) :=
  Permission.PbModelClone.wp_proof Permission.PbModelMergeFrom.wp_proof

/-- **`authpb.Permission`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbPermC_codecOk_linked : PbCodecOk (pbPermC (GF := GF)) :=
  pbPermC_codecOk Permission.wp_PbModelSize Permission.wp_PbModelAppend
    Permission.PbModelIsInit.wp_proof Permission.PbModelIsNil.wp_proof Permission.wp_PbModelUnmarshal
    Permission.wp_PbModelClone

/-- **`authpb.Permission`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbPermC_ownedOk_linked : PbOwnedOk (pbPermC (GF := GF)) pbPermO :=
  pbPermC_ownedOk Permission.wp_PbModelSizeOwned Permission.wp_PbModelAppend
    Permission.PbModelIsInit.wp_proof Permission.PbModelIsNil.wp_proof Permission.wp_PbModelUnmarshal
    Permission.PbModelReset.wp_proof

/-- **`pbPermC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbPermC_marshalFailOk_linked :
    PbMarshalFailOk (pbPermC (GF := GF)) pbPermO :=
  pbMarshalFailOk_of_total _ _ pbPermC_codecOk_linked
    pbPermC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbPermC_codecOk_linked
#print axioms pbPermC_ownedOk_linked
#print axioms pbPermC_marshalFailOk_linked

end EtcdGrove
end Perennial
