/-
The proof of `Spec/google_golang_org/grpc/peer/NewContext.lean`, over grpc's translated body and Perennial's `context.WithValue` (at
grpc's key `peerKey{}`, an empty struct: comparable).
-/
module

public import Spec.google_golang_org.grpc.peer.NewContext
public import Perennial.Spec.context.WithValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.peer.Assumptions]
variable [context_sem : _root_.Perennial.context.Assumptions]

/-- grpc's `peerKey` (an empty struct) is comparable. -/
theorem peer.peerKey_comparable :
    reflect.comparableN 1 google_golang_org.grpc.peer.peerKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.peer.peerKey.ty =
      go.StructType google_golang_org.grpc.peer.peerKey.fields :=
    go.is_underlying
  have hf : google_golang_org.grpc.peer.peerKey.fields = [] := by
    unfold google_golang_org.grpc.peer.peerKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.peer.peerKey.ty = false := by
    unfold google_golang_org.grpc.peer.peerKey.ty; decide
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem peer.NewContext.wp_proof
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    peer.NewContext.spec (GF := GF) (hG := hG) := by
  intro ctx p
  wp_start as #Hpkg
  wp_auto
  wp_apply (wp_WithValue ctx
      ⟨google_golang_org.grpc.peer.peerKey.ty, #(zero_val google_golang_org.grpc.peer.peerKey)⟩ _ 1
      peer.peerKey_comparable) as %q ⟨#Hp, #Hk, #Hv⟩
  iapply HΦ
  iframe Hp Hk Hv

end proof

end EtcdGrove
end Perennial
