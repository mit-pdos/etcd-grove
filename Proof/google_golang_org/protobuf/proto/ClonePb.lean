/-
The proof of `Spec/google_golang_org/protobuf/proto/ClonePb.lean` (#37 S3c-generic, 2026-12-03; until then
the trust-boundary axiom): `Clone(m)` of a non-nil interface is `modelOf(m).PbModelClone().(Message)`
(`models/protobuf-go/proto/merge.go`): the type's `PbModelClone`, whose contract at the type is
`PbCodecOk`'s (the premise `PbCodecOk I`), and the assertion to `Message`, which `*T` implements.
-/
module

public import Spec.google_golang_org.protobuf.proto.ClonePb
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.ClonePb.wp_proof : proto.ClonePb.spec (GF := GF) (hG := hG) := by
  intro I hI l c
  obtain ⟨hty, htyM, fresh, -, -, -, -, -, wp_Clone⟩ := hI
  wp_start as #Hro
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_Clone l c) $$ [$Hro] as %l' Hc
  simp only [htyM, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial
