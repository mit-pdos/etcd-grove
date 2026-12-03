/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalConfChange.lean`, over the protobuf model's
code (#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): `Unmarshal` runs `modelUnmarshal` with
the default options, which dispatches through `modelOf` (`proto.modelOfTyped`) to `PbModelUnmarshal`. A
success decodes the bytes into the conf change (`cc1DecodeC`, whose getters are `ccDecodeV1`'s:
`cc1DecodeRaw_eq`), frozen into today's `ownConfChange` (`cc1DecSt_own`, the unknown fields valid by
`cc1DecodeC_uf`); a failure leaves the message owned in some decoding state.
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalConfChange
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelUnmarshal
public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem proto.UnmarshalConfChange.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raftpb.ConfChange.PbModelUnmarshal.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalConfChange.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfChange.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro d bs dq p x
  wp_start as ⟨Hb, Hp⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_apply +noauto (wp_Unmarshal p x d dq bs) $$ [$Hp $Hb] as %err ⟨Hb, Hr⟩
  have hdec : ccDecodeV1 bs = (cc1DecodeC bs).map cc1Model := by
    unfold ccDecodeV1; rw [cc1DecodeRaw_eq]; cases cc1DecodeC bs <;> rfl
  rw [hdec]
  cases hc : cc1DecodeC bs with
  | none =>
    simp only [Option.map_none]
    icases Hr with ⟨%Herr, %c', Hst⟩
    iunfold cc1DecSt at Hst
    icases Hst with ⟨%v, Hl, -⟩
    wp_auto
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro; exact Herr
    iexists v; iexact Hl
  | some c =>
    simp only [Option.map_some]
    icases Hr with ⟨%Herr, Hst⟩
    imod cc1DecSt_own p c (cc1DecodeC_uf hc) ⊤ $$ Hst with Hown
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
