/-
The proof of `Spec/google_golang_org/grpc/metadata/NewOutgoingContext.lean` over grpc's translated body
(`metadata.go:243`): `context.WithValue(ctx, mdOutgoingKey{}, rawMD{md: md})`, whose `*valueCtx` answers
grpc's key with the `rawMD` (`metadata.outMD_ownKey`).
-/
module

public import Spec.google_golang_org.grpc.metadata.NewOutgoingContext
public import Perennial.Spec.context.WithValue
public import Proof.google_golang_org.grpc.metadata.AppendToOutgoingContext

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode google_golang_org.grpc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]
variable [md_sem : google_golang_org.grpc.metadata.Assumptions]

theorem metadata.NewOutgoingContext.wp_proof
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    metadata.NewOutgoingContext.spec (GF := GF) (hG := hG) := by
  intro ctx md f
  wp_start as #Hb
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_WithValue ctx ⟨google_golang_org.grpc.metadata.mdOutgoingKey.ty,
      #(zero_val google_golang_org.grpc.metadata.mdOutgoingKey)⟩ _ 2
      metadata.mdOutgoingKey_comparableN) $$ [$Pctx] as %q ⟨#Hf, #Hk, #Hv⟩
  ihave #Hom := metadata.outMD_ownKey q ctx _ f $$ [$Hf $Hk $Hv $Hb]
  iapply HΦ
  iframe #

end proof

end EtcdGrove
end Perennial
