/-
Proof of `Spec/google_golang_org/grpc/decodeMetadataHeaderE.lean` (#81 stage A7): as
`decodeMetadataHeader.lean`, over `decodeBinHeaderE`, keeping the error's `fmtErrorOkOrNil`.
-/
module

public import Spec.google_golang_org.grpc.decodeMetadataHeaderE
public import Spec.google_golang_org.grpc.decodeBinHeaderE
public import Perennial.Spec.strings.HasSuffix

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.decodeMetadataHeaderE.wp_proof
    (wp_HasSuffix : _root_.Perennial.strings.HasSuffix.spec (GF := GF) (hG := hG))
    (wp_decodeBinHeader : grpc.decodeBinHeaderE.spec (GF := GF) (hG := hG)) :
    grpc.decodeMetadataHeaderE.spec (GF := GF) (hG := hG) := by
  intro k v
  wp_start as #Hpkg
  unfold grpcHdr.mdHdrDec
  wp_auto
  wp_apply (wp_HasSuffix k go!"-bin")
  wp_if_destruct
  · simp only [Hif, ↓reduceIte]
    wp_apply (wp_decodeBinHeader v) as %b %err ⟨%bs, Hbs, %h, #Hfe⟩
    try wp_auto
    wp_apply (wp_bytes_to_string _ _ _) $$ Hbs as Hbs
    try wp_auto
    iapply HΦ
    iframe Hfe
    ipureintro
    exact h
  · simp only [Hif, ↓reduceIte]
    iapply HΦ
    isplitl []
    · ipureintro
      exact ⟨by simp, fun out h => (Option.some.inj h)⟩
    iapply fmtErrorOkOrNil_nil

end proof

end EtcdGrove
end Perennial
