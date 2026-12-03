/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalConfChangeV2.lean`, over the protobuf model's
code (#37 stage S3d; until 2026-12-03 the trust boundary, an axiom): `Unmarshal` runs `modelUnmarshal` with
the default options, which dispatches through `modelOf` (`proto.modelOfTyped`) to `PbModelUnmarshal`. A
success decodes the bytes into the conf change (`cc2DecodeC`, whose getters are `ccDecodeV2`'s:
`cc2DecodeRaw_eq`), frozen into today's `ownConfChangeV2` (`cc2DecSt_own`, the unknown fields valid by
`cc2DecodeC_uf`, the changes' by `cc2DecodeC_chUf`); a failure leaves the message owned in some decoding state.
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalConfChangeV2
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__PbModelUnmarshal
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

theorem proto.UnmarshalConfChangeV2.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raftpb.ConfChangeV2.PbModelUnmarshal.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalConfChangeV2.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType raftpb.ConfChangeV2.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro d bs dq p x
  wp_start as ⟨Hb, Hp⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  wp_apply +noauto (wp_Unmarshal p x d dq bs) $$ [$Hp $Hb] as %err ⟨Hb, Hr⟩
  have hdec : ccDecodeV2 bs = (cc2DecodeC bs).map cc2Model := by
    unfold ccDecodeV2; rw [cc2DecodeRaw_eq]
    cases cc2DecodeC bs with
    | none => rfl
    | some c => simp [cc2Model, ccsModel, List.map_map, Function.comp_def]
  rw [hdec]
  cases hc : cc2DecodeC bs with
  | none =>
    simp only [Option.map_none]
    icases Hr with ⟨%Herr, %c', Hst⟩
    iunfold cc2DecSt at Hst
    icases Hst with ⟨%v, %ls, Hl, -⟩
    wp_auto
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro; exact Herr
    iexists v; iexact Hl
  | some c =>
    simp only [Option.map_some]
    icases Hr with ⟨%Herr, Hst⟩
    imod cc2DecSt_own p c (cc2DecodeC_uf hc) (cc2DecodeC_chUf hc) ⊤ $$ Hst with Hown
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
