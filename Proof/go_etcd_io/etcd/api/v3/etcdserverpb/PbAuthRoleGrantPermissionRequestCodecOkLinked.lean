/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthRoleGrantPermissionRequest`, closed** (#37 S4.3 batch H, by the S4.1 recipe,
2026-12-04): `pbAuthRoleGrantPermissionReqC_codecOk` and `pbAuthRoleGrantPermissionReqC_ownedOk` (`PbAuthRoleGrantPermissionRequestCodecOk.lean`) applied
to the proofs of `AuthRoleGrantPermissionRequest`'s generated methods and of its sub-message's (`authpb.Permission`, linked
in `PbPermissionCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A
linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbPermissionCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleGrantPermissionRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequestMarshalFailOk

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelSize : AuthRoleGrantPermissionRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Permission.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelSizeOwned : AuthRoleGrantPermissionRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 Permission.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelAppend : AuthRoleGrantPermissionRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    Permission.wp_PbModelSize
    Permission.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelUnmarshal : AuthRoleGrantPermissionRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelUnmarshal.wp_proof
    (AuthRoleGrantPermissionRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthRoleGrantPermissionRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        Permission.wp_PbModelDecode ValidUTF8.wp))

theorem AuthRoleGrantPermissionRequest.wp_PbModelClone : AuthRoleGrantPermissionRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelClone.wp_proof
    (AuthRoleGrantPermissionRequest.PbModelMergeFrom.wp_proof Permission.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthRoleGrantPermissionReqC_codecOk_linked : PbCodecOk (pbAuthRoleGrantPermissionReqC (GF := GF)) :=
  pbAuthRoleGrantPermissionReqC_codecOk AuthRoleGrantPermissionRequest.wp_PbModelSize AuthRoleGrantPermissionRequest.wp_PbModelAppend
    AuthRoleGrantPermissionRequest.PbModelIsInit.wp_proof AuthRoleGrantPermissionRequest.PbModelIsNil.wp_proof AuthRoleGrantPermissionRequest.wp_PbModelUnmarshal
    AuthRoleGrantPermissionRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthRoleGrantPermissionReqC_ownedOk_linked : PbOwnedOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO :=
  pbAuthRoleGrantPermissionReqC_ownedOk AuthRoleGrantPermissionRequest.wp_PbModelSizeOwned AuthRoleGrantPermissionRequest.wp_PbModelAppend
    AuthRoleGrantPermissionRequest.PbModelIsInit.wp_proof AuthRoleGrantPermissionRequest.PbModelIsNil.wp_proof AuthRoleGrantPermissionRequest.wp_PbModelUnmarshal
    AuthRoleGrantPermissionRequest.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelAppendFail : AuthRoleGrantPermissionRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    Permission.wp_PbModelSize
    Permission.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthRoleGrantPermissionReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO :=
  pbAuthRoleGrantPermissionReqC_marshalFailOk AuthRoleGrantPermissionRequest.wp_PbModelSize AuthRoleGrantPermissionRequest.wp_PbModelAppendFail
    AuthRoleGrantPermissionRequest.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem AuthRoleGrantPermissionRequest.wp_PbModelAppendExact : AuthRoleGrantPermissionRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthRoleGrantPermissionRequest.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    Permission.wp_PbModelSize
    Permission.wp_PbModelAppend

/-- **`etcdserverpb.AuthRoleGrantPermissionRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthRoleGrantPermissionReqC_exactOk_linked : PbExactOk (pbAuthRoleGrantPermissionReqC (GF := GF)) pbAuthRoleGrantPermissionReqO
    (fun c => (pbAuthRoleGrantPermissionReqC (GF := GF)).data.marshals ((pbAuthRoleGrantPermissionReqC (GF := GF)).data.modelOf c)) :=
  pbAuthRoleGrantPermissionReqC_exactOk AuthRoleGrantPermissionRequest.wp_PbModelSize AuthRoleGrantPermissionRequest.wp_PbModelSizeOwned AuthRoleGrantPermissionRequest.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthRoleGrantPermissionReqC_codecOk_linked
#print axioms pbAuthRoleGrantPermissionReqC_ownedOk_linked
#print axioms pbAuthRoleGrantPermissionReqC_exactOk_linked
#print axioms pbAuthRoleGrantPermissionReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
