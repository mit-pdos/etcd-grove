/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalUser.lean`, over the protobuf model's code and
`authpb.User`'s generated codec (#91 landing B2, 2026-12-23; until then the trust boundary, an axiom, false without
its size premise): the generic `proto.Marshal` of an owned message (`proto.MarshalPbOwnedM.spec`) at the message's own
references (`pbAuthUserOAt r`), so that the caller gets back the slices and the `Options` it had
(`auth.ownUser_ownP`). The codec's contracts (`PbCodecOk`, `PbOwnedMarshalOk`) are premises, closed in
`authpb/PbUserCodecOkLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalUser
public import Spec.google_golang_org.protobuf.proto.MarshalPbOwnedM
public import Proof.go_etcd_io.etcd.server.v3.auth.UserCodec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

theorem proto.MarshalUser.wp_proof
    (wp_Marshal : proto.MarshalPbOwnedM.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbAuthUserC (GF := GF)))
    (hown : ∀ r : AuthUserRefs, PbOwnedMarshalOk (pbAuthUserC (GF := GF)) (pbAuthUserOAt r)) :
    proto.MarshalUser.spec (GF := GF) (hG := hG) := by
  intro p x hutf hsz
  rw [auth.userEncode_length] at hsz
  wp_start_folded as Hu
  ihave ⟨%r, %sc, Hm, Hback⟩ := auth.ownUser_ownP p x $$ Hu
  have hw := wp_Marshal _ hcodec _ (hown r) p (auth.userC x) (auth.userC_strOk x hutf) hsz
  simp only [pbAuthUserC_ty] at hw
  have he : pbEncC (pbAuthUserC (GF := GF)) (auth.userC x) = auth.userEncode x := rfl
  rw [he] at hw
  wp_apply hw $$ [Hm]
    as %d ⟨Hm, Hd, Hcap, -⟩
  · show _ ⊢ iprop(∃ sc : w32, authUserOwnP (GF := GF) p (auth.userC x) r sc)
    iintro ⟨-, Hm⟩
    iexists sc; iexact Hm
  ihave Hm : authUserOwnPFresh (GF := GF) p (auth.userC x) r $$ [Hm]
  · iexact Hm
  iunfold authUserOwnPFresh at Hm
  icases Hm with ⟨Hm, -⟩
  ihave Hu := Hback $$ %_ Hm
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
