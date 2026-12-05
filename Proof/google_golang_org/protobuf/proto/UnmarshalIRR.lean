/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalIRR.lean`, over the protobuf model's code (as
`UnmarshalConfChange.lean`): `Unmarshal` runs `modelUnmarshal` with the default options, which dispatches through
`modelOf` (`proto.modelOfTyped`) to `PbModelUnmarshal` (its decoding-state variant, `specDec`). Proved at
`HasLC.hasLC` only: `specDec` is linked there (`PbInternalRaftRequestUnmarshalDecLinked.lean`, as the sub-message
types' decoders), so `etc/gen-link.py` links this result, and those over it, in its `links_hasLC` section.
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalIRR
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.InternalRaftRequest__PbModelUnmarshal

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem proto.UnmarshalIRR.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : InternalRaftRequest.PbModelUnmarshal.specDec (GF := GF) (hG := hG)) :
    proto.UnmarshalIRR.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.InternalRaftRequest.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro d bs dq p x
  wp_start as ⟨Hb, Hp⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  ihave Hp : irrAny (GF := GF) p $$ [Hp]
  · iunfold irrAny; iexists x; iexact Hp
  wp_apply +noauto (wp_Unmarshal p d dq bs) $$ [$Hp $Hb] as %err ⟨Hb, Hr⟩
  cases hc : irrDecodeC bs with
  | none =>
    simp only
    icases Hr with ⟨⟨%e, %Herr, -⟩, Hst⟩
    iunfold irrAny at Hst
    icases Hst with ⟨%v, Hl⟩
    wp_auto
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro; subst Herr; nofun
    iexists v; iexact Hl
  | some c =>
    simp only
    icases Hr with ⟨%Herr, Hst⟩
    wp_auto
    iapply HΦ
    iframe
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
