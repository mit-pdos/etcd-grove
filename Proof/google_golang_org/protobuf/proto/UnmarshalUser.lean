/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalUser.lean`, over the protobuf model's code and
`authpb.User`'s generated codec (#91 landing B2, 2026-12-23; until then the trust boundary, an axiom): the generic
`proto.Unmarshal` into an owned message (`proto.UnmarshalPbReuse.spec`); the bytes are the encoding of the record's
content, which marshals (its roles valid UTF-8) with valid unknown fields, so the decoded content is that one, and the
decoded message is the `ownUserX` (`auth.authUserDecC_X`). The codec's contracts (`PbCodecOk`, `PbOwnedOk`) are
premises, closed in `authpb/PbUserCodecOkLinked.lean`.
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalUser
public import Spec.google_golang_org.protobuf.proto.UnmarshalPbReuse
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

theorem proto.UnmarshalUser.wp_proof
    (wp_Unmarshal : proto.UnmarshalPbReuse.spec (GF := GF) (hG := hG))
    (hcodec : PbCodecOk (pbAuthUserC (GF := GF)))
    (hown : PbOwnedOk (pbAuthUserC (GF := GF)) pbAuthUserO) :
    proto.UnmarshalUser.spec (GF := GF) (hG := hG) := by
  intro b x p v dq hutf
  have hm := auth.userC_strOk x hutf
  have hu : (pbAuthUserC (GF := GF)).data.ufValid (auth.userC x) :=
    (pbAuthUserC_ufValid _).2 (auth.userC_ufValid x)
  wp_start_folded as ⟨Hb, Hp⟩
  ihave Hp : (pbAuthUserO (GF := GF)).anyC p $$ [Hp]
  · show _ ⊢ authUserAny (GF := GF) p
    unfold authUserAny
    iintro ⟨-, Hp⟩; iexists v; iexact Hp
  have hw := wp_Unmarshal _ hcodec _ hown b (auth.userEncode x) dq p
  simp only [pbAuthUserC_ty] at hw
  iapply wp_fupd
  wp_apply hw $$ [$Hb $Hp] as %err ⟨Hb, %Herr, Hr, -⟩
  have he : err = GoInterface.nil := Herr ⟨auth.userC x, hm, hu, rfl⟩
  subst he
  ihave ⟨%c, Hc, %H⟩ := Hr $$ []
  · ipureintro; rfl
  obtain ⟨-, -, -, H⟩ := H
  have hc := H (auth.userC x) hm hu rfl
  subst hc
  ihave Hc : authUserDecC (GF := GF) p (auth.userC x) $$ [Hc]
  · iexact Hc
  imod (auth.authUserDecC_X ⊤ p x) $$ Hc with Hc
  imodintro
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
