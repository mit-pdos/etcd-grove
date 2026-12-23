/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalRole.lean`, over the protobuf model's code and
`authpb.Role`'s generated codec (#91 landing B2, 2026-12-23; until then the trust boundary, an axiom): `Unmarshal` runs
`modelUnmarshal` with the default options, which dispatches through `modelOf` (`proto.modelOfTyped`) to
`PbModelUnmarshal`; a role's encoding decodes back to its content (`authRoleDecodeC_enc`), and the decoded message is
the `ownRoleX` (`auth.authRoleDecSt_X`, its bounds the encoding's: a slice's length is below `2 ^ 63`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalRole
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.etcd.api.v3.authpb.Role__PbModelUnmarshal
public import Proof.go_etcd_io.etcd.server.v3.auth.RoleCodec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.authpb.Assumptions]

set_option goose.wp.extras true

theorem proto.UnmarshalRole.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : Role.PbModelUnmarshal.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalRole.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType authpb.Role.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro b x p v dq
  wp_start as ⟨Hb, Hp⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  have hb : (auth.roleEncode x).length < 2 ^ 63 := by have := Hlen.1; word
  have hdec : authRoleDecodeC (auth.roleEncode x) = some (auth.roleC x) := by
    refine authRoleDecodeC_enc (auth.roleC x) ⟨ufWire_nil _, ?_⟩ (by rw [← auth.roleEncode_length]; exact hb)
    intro k hk
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hk
    exact ufWire_nil _
  ihave Hp : authRoleAny (GF := GF) p $$ [Hp]
  · unfold authRoleAny; iexists v; iexact Hp
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_apply +noauto (wp_Unmarshal p b dq (auth.roleEncode x)) $$ [$Hp $Hb] as %err ⟨Hb, Hr⟩
  rw [hdec]
  simp only
  icases Hr with ⟨%Herr, Hst⟩
  subst Herr
  imod (auth.authRoleDecSt_X ⊤ p x hb) $$ Hst with Hst
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
