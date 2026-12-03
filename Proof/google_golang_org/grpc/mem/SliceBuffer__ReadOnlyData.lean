/-
Proof of `Spec/google_golang_org/grpc/mem/SliceBuffer__ReadOnlyData.lean` (grpc-mem, 2026-12-03).
-/
module

public import Spec.google_golang_org.grpc.mem.SliceBuffer__ReadOnlyData

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

theorem grpc.mem.SliceBuffer__ReadOnlyData.wp_proof : grpc.mem.SliceBuffer__ReadOnlyData.spec (GF := GF) (hG := hG) := by
  intro sl
  wp_start
  wp_auto
  wp_end

end proof

end EtcdGrove
end Perennial
