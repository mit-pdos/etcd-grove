/-
**`PbCodecOk` and `PbOwnedOk` at `etcdserverpb.AuthUserAddRequest`, closed** (#37 S4.3 batch F, by the S4.1 recipe,
2026-12-03): `pbAuthUserAddReqC_codecOk` and `pbAuthUserAddReqC_ownedOk` (`PbAuthUserAddRequestCodecOk.lean`) applied
to the proofs of `AuthUserAddRequest`'s generated methods and of its sub-message's (`authpb.UserAddOptions`, linked
in `PbUserAddOptionsCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`). Neither rests on an axiom of this repository (`#print axioms`: Lean's only). A
linking module; nothing imports it.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequestCodecOk
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptionsCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.AuthUserAddRequest__PbModelReset
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequestMarshalFailOk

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
theorem AuthUserAddRequest.wp_PbModelSize : AuthUserAddRequest.PbModelSize.spec (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 UserAddOptions.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserAddRequest.wp_PbModelSizeOwned : AuthUserAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 UserAddOptions.wp_PbModelSize

open models_lab.pbcodec in
theorem AuthUserAddRequest.wp_PbModelAppend : AuthUserAddRequest.PbModelAppend.spec (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    UserAddOptions.wp_PbModelSize
    UserAddOptions.wp_PbModelAppend

open models_lab.pbcodec in
theorem AuthUserAddRequest.wp_PbModelUnmarshal : AuthUserAddRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelUnmarshal.wp_proof
    (AuthUserAddRequest.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (AuthUserAddRequest.PbModelDecodeField.wp_proof ConsumeBytes.wp SkipField.wp AppendTag.wp
        UserAddOptions.wp_PbModelDecode ValidUTF8.wp))

theorem AuthUserAddRequest.wp_PbModelClone : AuthUserAddRequest.PbModelClone.spec (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelClone.wp_proof
    (AuthUserAddRequest.PbModelMergeFrom.wp_proof UserAddOptions.PbModelMergeFrom.wp_proof)

/-- **`etcdserverpb.AuthUserAddRequest`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserAddReqC_codecOk_linked : PbCodecOk (pbAuthUserAddReqC (GF := GF)) :=
  pbAuthUserAddReqC_codecOk AuthUserAddRequest.wp_PbModelSize AuthUserAddRequest.wp_PbModelAppend
    AuthUserAddRequest.PbModelIsInit.wp_proof AuthUserAddRequest.PbModelIsNil.wp_proof AuthUserAddRequest.wp_PbModelUnmarshal
    AuthUserAddRequest.wp_PbModelClone

/-- **`etcdserverpb.AuthUserAddRequest`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserAddReqC_ownedOk_linked : PbOwnedOk (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO :=
  pbAuthUserAddReqC_ownedOk AuthUserAddRequest.wp_PbModelSizeOwned AuthUserAddRequest.wp_PbModelAppend
    AuthUserAddRequest.PbModelIsInit.wp_proof AuthUserAddRequest.PbModelIsNil.wp_proof AuthUserAddRequest.wp_PbModelUnmarshal
    AuthUserAddRequest.PbModelReset.wp_proof

open models_lab.pbcodec in
theorem AuthUserAddRequest.wp_PbModelAppendFail : AuthUserAddRequest.PbModelAppend.specFail (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelAppend.wp_proofFail AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    UserAddOptions.wp_PbModelSize
    UserAddOptions.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserAddRequest`'s generated marshal refuses a content that does not marshal**
(`PbMarshalFailOk`), over its methods' linked proofs. -/
theorem pbAuthUserAddReqC_marshalFailOk_linked : PbMarshalFailOk (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO :=
  pbAuthUserAddReqC_marshalFailOk AuthUserAddRequest.wp_PbModelSize AuthUserAddRequest.wp_PbModelAppendFail
    AuthUserAddRequest.PbModelIsInit.wp_proof

open models_lab.pbcodec in
theorem AuthUserAddRequest.wp_PbModelAppendExact : AuthUserAddRequest.PbModelAppend.specExact (GF := GF) (hG := hG) :=
  AuthUserAddRequest.PbModelAppend.wp_proofExact AppendTag.wp AppendVarint.wp AppendString.wp ValidString.wp
    UserAddOptions.wp_PbModelSize
    UserAddOptions.wp_PbModelAppend

/-- **`etcdserverpb.AuthUserAddRequest`'s generated marshal writes the content's encoding at every size** (`PbExactOk`), over the
linked proofs. -/
theorem pbAuthUserAddReqC_exactOk_linked : PbExactOk (pbAuthUserAddReqC (GF := GF)) pbAuthUserAddReqO
    (fun c => (pbAuthUserAddReqC (GF := GF)).data.marshals ((pbAuthUserAddReqC (GF := GF)).data.modelOf c)) :=
  pbAuthUserAddReqC_exactOk AuthUserAddRequest.wp_PbModelSize AuthUserAddRequest.wp_PbModelSizeOwned AuthUserAddRequest.wp_PbModelAppendExact

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserAddReqC_codecOk_linked
#print axioms pbAuthUserAddReqC_ownedOk_linked
#print axioms pbAuthUserAddReqC_exactOk_linked
#print axioms pbAuthUserAddReqC_marshalFailOk_linked

end EtcdGrove
end Perennial
