/-
Proof of `Spec/google_golang_org/grpc/grpclog/NewLoggerV2.lean`: `internal.NewLoggerV2` at the zero configuration. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Spec.google_golang_org.grpc.grpclog.NewLoggerV2
public import Spec.google_golang_org.grpc.grpclog.internal.NewLoggerV2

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
variable [package_sem : google_golang_org.grpc.grpclog.Assumptions]

theorem grpclog.NewLoggerV2.wp_proof (wp_NewLoggerV2 : grpclog.internal.NewLoggerV2.spec (GF := GF) (hG := hG)) :
    grpclog.NewLoggerV2.spec (GF := GF) (hG := hG) := by
  intro infoW warningW errorW
  wp_start as ⟨#Hi, #Hw, #He⟩
  ihave #Hin : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog.internal $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_NewLoggerV2 infoW warningW errorW _ $$ [] as %l -
  · iframe #
  try wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
