/-
Proof of `Spec/google_golang_org/protobuf/proto/SizePbFail.lean` (#37, 2026-12-04): `proto.SizePbFresh`'s
proof, with `PbMarshalFailOk`'s `PbModelSize(false)` clause and witness (`pbMarshalFailOk_fresh`).
-/
module

public import Spec.google_golang_org.protobuf.proto.SizePbFail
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

theorem proto.SizePbFail.wp_proof : proto.SizePbFail.spec (GF := GF) (hG := hG) := by
  intro I hI O hfo l c hs
  obtain ⟨hty, -⟩ := hI
  obtain ⟨fresh, hf, wp_Size⟩ := pbMarshalFailOk_fresh I O hfo
  wp_start as #Hro
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_Size l c) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
  ihave Hfr := Hfr $$ %(by omega)
  ihave #Hp := pbFailFresh_intro I fresh hf l c $$ Hfr
  iapply HΦ
  iframe Hp
  ipureintro
  exact Hn (by omega)

end proof

end EtcdGrove
end Perennial
