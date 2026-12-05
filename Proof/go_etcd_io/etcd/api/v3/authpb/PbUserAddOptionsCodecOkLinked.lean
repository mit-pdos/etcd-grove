/-
**`PbCodecOk` and `PbOwnedOk` at `authpb.UserAddOptions`, closed** (#37 S4.3 batch F, 2026-12-03):
`pbUserAddOptsC_codecOk` and `pbUserAddOptsC_ownedOk` (`PbUserAddOptionsCodecOk.lean`) applied to the proofs of
`UserAddOptions`'s generated methods, themselves applied to the proofs of their callees (`models.lab`'s
`pbcodec`, linked in `Net/Proof/models_lab/Results.lean`; `sync/atomic`, Perennial's `Link`). Neither
rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module; nothing imports it.
(`UserAddOptions`'s methods are linked here only: no `Link.lean` reaches them until a client's proof calls
`proto` at this type.)
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptionsCodecOk
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.authpb.UserAddOptions__PbModelReset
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

theorem UserAddOptions.wp_PbModelSize : UserAddOptions.PbModelSize.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelSize.wp_proof models_lab.pbcodec.SizeVarint.wp models_lab.pbcodec.EncodeBool.wp
    _root_.Perennial.sync.atomic.wp_LoadInt32 _root_.Perennial.sync.atomic.wp_StoreInt32

theorem UserAddOptions.wp_PbModelSizeOwned : UserAddOptions.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelSize.wp_proofOwned models_lab.pbcodec.SizeVarint.wp
    models_lab.pbcodec.EncodeBool.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32

theorem UserAddOptions.wp_PbModelAppend : UserAddOptions.PbModelAppend.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelAppend.wp_proof models_lab.pbcodec.AppendTag.wp models_lab.pbcodec.AppendVarint.wp models_lab.pbcodec.EncodeBool.wp

theorem UserAddOptions.wp_PbModelDecodeField : UserAddOptions.PbModelDecodeField.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelDecodeField.wp_proof models_lab.pbcodec.ConsumeVarint.wp
    models_lab.pbcodec.SkipField.wp models_lab.pbcodec.AppendTag.wp

theorem UserAddOptions.wp_PbModelDecode : UserAddOptions.PbModelDecode.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelDecode.wp_proof models_lab.pbcodec.ConsumeFieldTag.wp UserAddOptions.wp_PbModelDecodeField

theorem UserAddOptions.wp_PbModelUnmarshal : UserAddOptions.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelUnmarshal.wp_proof UserAddOptions.wp_PbModelDecode

theorem UserAddOptions.wp_PbModelClone : UserAddOptions.PbModelClone.spec (GF := GF) (hG := hG) :=
  UserAddOptions.PbModelClone.wp_proof UserAddOptions.PbModelMergeFrom.wp_proof

/-- **`authpb.UserAddOptions`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbUserAddOptsC_codecOk_linked : PbCodecOk (pbUserAddOptsC (GF := GF)) :=
  pbUserAddOptsC_codecOk UserAddOptions.wp_PbModelSize UserAddOptions.wp_PbModelAppend
    UserAddOptions.PbModelIsInit.wp_proof UserAddOptions.PbModelIsNil.wp_proof UserAddOptions.wp_PbModelUnmarshal
    UserAddOptions.wp_PbModelClone

/-- **`authpb.UserAddOptions`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbUserAddOptsC_ownedOk_linked : PbOwnedOk (pbUserAddOptsC (GF := GF)) pbUserAddOptsO :=
  pbUserAddOptsC_ownedOk UserAddOptions.wp_PbModelSizeOwned UserAddOptions.wp_PbModelAppend
    UserAddOptions.PbModelIsInit.wp_proof UserAddOptions.PbModelIsNil.wp_proof UserAddOptions.wp_PbModelUnmarshal
    UserAddOptions.PbModelReset.wp_proof

/-- **`pbUserAddOptsC`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`): every content marshals (`pbMarshalFailOk_of_total`, over the two linked
contracts). -/
theorem pbUserAddOptsC_marshalFailOk_linked :
    PbMarshalFailOk (pbUserAddOptsC (GF := GF)) pbUserAddOptsO :=
  pbMarshalFailOk_of_total _ _ pbUserAddOptsC_codecOk_linked
    pbUserAddOptsC_ownedOk_linked (fun _ => trivial)

end linked

-- the axioms of the checks: Lean's only
#print axioms pbUserAddOptsC_codecOk_linked
#print axioms pbUserAddOptsC_ownedOk_linked
#print axioms pbUserAddOptsC_marshalFailOk_linked

end EtcdGrove
end Perennial
