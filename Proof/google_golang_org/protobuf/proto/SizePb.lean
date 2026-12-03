/-
The proof of `Spec/google_golang_org/protobuf/proto/SizePb.lean` (#37 S3c-generic, 2026-12-03; until then
the trust-boundary axiom): `Size(m)` is `MarshalOptions{}.Size(m)`, which dispatches through `modelOf` to
the type's `PbModelSize(false)` (`models/protobuf-go/proto/size.go`), whose contract at a registered
type is `PbCodecOk`'s (`pbRegistryOk`, `PbRegistry.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.SizePb
public import Proof.google_golang_org.protobuf.proto.PbRegistry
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

theorem proto.SizePb.wp_proof : proto.SizePb.spec (GF := GF) (hG := hG) := by
  intro I hI l c
  obtain ⟨hty, -, fresh, -, wp_Size, -⟩ := pbRegistryOk I hI
  wp_start as #Hro
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf_pb I hty l)
  wp_apply (wp_Size l c) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
  iapply HΦ
  ipureintro
  exact Hn

end proof

end EtcdGrove
end Perennial
