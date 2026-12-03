/-
The proof of `Spec/google_golang_org/protobuf/proto/SizePbFresh.lean` (#37 S3; until 2026-12-03 an interim
trust-boundary axiom, branch `pb37-cacheghost/2026-12-03`): `Size(m)` is `MarshalOptions{}.Size(m)`, the
message's `PbModelSize(false)` (`models/protobuf-go/proto/size.go`), whose contract at a registered type
(`PbCodecOk`, `pbRegistryOk`) gives the size and the type's freshness witness, which meets `PbFreshOk`: so
`pbCacheFresh` (`PbCacheFresh.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.SizePbFresh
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

theorem proto.SizePbFresh.wp_proof : proto.SizePbFresh.spec (GF := GF) (hG := hG) := by
  intro I hI l c hs
  obtain ⟨hty, -, fresh, hf, wp_Size, -⟩ := pbRegistryOk I hI
  wp_start as #Hro
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf_pb I hty l)
  wp_apply (wp_Size l c) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
  ihave Hfr := Hfr $$ %(by omega)
  ihave #Hp := pbCacheFresh_intro I fresh hf l c $$ Hfr
  iapply HΦ
  iframe Hp
  ipureintro
  exact Hn (by omega)

end proof

end EtcdGrove
end Perennial
