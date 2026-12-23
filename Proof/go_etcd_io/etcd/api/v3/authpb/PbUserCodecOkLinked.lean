/-
**`PbCodecOk`, `PbOwnedOk` and `PbOwnedMarshalOk` at `authpb.User`, closed** (#91 landing B2, 2026-12-23): the
theorems of `PbUserCodecOk.lean` applied to the proofs of `User`'s generated methods and of its sub-message's
(`PbUserAddOptionsCodecOkLinked.lean`), over `models.lab`'s `pbcodec` (`Net/Proof/models_lab/Results.lean`) and
`sync/atomic` (Perennial's `Link`), for `proto.MarshalUser` and `proto.UnmarshalUser` (the server's `Link.lean`).
None rests on an axiom of this repository (`#print axioms`: Lean's only). A linking module.
-/
module

public import Net.Proof.models_lab.Results
public import Perennial.Proof.sync.atomic.Link
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserCodecOk
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptionsCodecOkLinked
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelAppend
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelIsInit
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelIsNil
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelDecodeField
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelDecode
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelMergeFrom
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelClone
public import Proof.go_etcd_io.etcd.api.v3.authpb.User__PbModelReset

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

open models_lab.pbcodec in
theorem User.wp_PbModelSize : User.PbModelSize.spec (GF := GF) (hG := hG) :=
  User.PbModelSize.wp_proof SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 UserAddOptions.wp_PbModelSize

open models_lab.pbcodec in
theorem User.wp_PbModelSizeOwned : User.PbModelSize.specOwned (GF := GF) (hG := hG) :=
  User.PbModelSize.wp_proofOwned SizeVarint.wp _root_.Perennial.sync.atomic.wp_LoadInt32
    _root_.Perennial.sync.atomic.wp_StoreInt32 UserAddOptions.wp_PbModelSize

open models_lab.pbcodec in
theorem User.wp_PbModelAppend : User.PbModelAppend.spec (GF := GF) (hG := hG) :=
  User.PbModelAppend.wp_proof AppendTag.wp AppendVarint.wp AppendBytes.wp AppendString.wp ValidString.wp
    UserAddOptions.wp_PbModelSize
    UserAddOptions.wp_PbModelAppend

open models_lab.pbcodec in
theorem User.wp_PbModelUnmarshal : User.PbModelUnmarshal.spec (GF := GF) (hG := hG) :=
  User.PbModelUnmarshal.wp_proof
    (User.PbModelDecode.wp_proof ConsumeFieldTag.wp
      (User.PbModelDecodeField.wp_proof ConsumeBytes.wp CopyBytesOrNil.wp SkipField.wp AppendTag.wp
        UserAddOptions.wp_PbModelDecode ValidUTF8.wp))

theorem User.wp_PbModelClone : User.PbModelClone.spec (GF := GF) (hG := hG) :=
  User.PbModelClone.wp_proof
    (User.PbModelMergeFrom.wp_proof UserAddOptions.PbModelMergeFrom.wp_proof)

/-- **`authpb.User`'s generated methods meet `PbCodecOk`**, over their linked proofs. -/
theorem pbAuthUserC_codecOk_linked : PbCodecOk (pbAuthUserC (GF := GF)) :=
  pbAuthUserC_codecOk User.wp_PbModelSize User.wp_PbModelAppend
    User.PbModelIsInit.wp_proof User.PbModelIsNil.wp_proof User.wp_PbModelUnmarshal
    User.wp_PbModelClone

/-- **`authpb.User`'s owned predicates meet `PbOwnedOk`**, over their linked proofs. -/
theorem pbAuthUserC_ownedOk_linked : PbOwnedOk (pbAuthUserC (GF := GF)) pbAuthUserO :=
  pbAuthUserC_ownedOk User.wp_PbModelSizeOwned User.wp_PbModelAppend
    User.PbModelIsInit.wp_proof User.PbModelIsNil.wp_proof User.wp_PbModelUnmarshal
    User.PbModelReset.wp_proof

/-- **An owned `User` at the caller's references marshals**, over its methods' linked proofs. -/
theorem pbAuthUserOAt_marshalOk_linked (r : AuthUserRefs) :
    PbOwnedMarshalOk (pbAuthUserC (GF := GF)) (pbAuthUserOAt r) :=
  pbAuthUserOAt_marshalOk User.wp_PbModelSizeOwned User.wp_PbModelAppend User.PbModelIsInit.wp_proof
    User.PbModelIsNil.wp_proof r

end linked

-- the axioms of the checks: Lean's only
#print axioms pbAuthUserC_codecOk_linked
#print axioms pbAuthUserC_ownedOk_linked
#print axioms pbAuthUserOAt_marshalOk_linked

end EtcdGrove
end Perennial
