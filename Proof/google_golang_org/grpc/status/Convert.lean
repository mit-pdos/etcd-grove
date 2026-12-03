/-
The proof of `Spec/google_golang_org/grpc/status/Convert.lean`, over grpc's translated `Convert` and
`status.FromError`'s spec.
-/
module

public import Spec.google_golang_org.grpc.status.Convert
public import Spec.google_golang_org.grpc.status.FromError

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]

/-- `Convert(err)` is `FromError(err)`'s status. -/
theorem status.Convert.wp_proof
    (wp_FromError : status.FromError.spec (GF := GF) (hG := hG)) :
    status.Convert.spec (GF := GF) (hG := hG) := by
  intro err m c
  wp_start as Hpre
  wp_auto
  wp_apply (wp_FromError err m c) $$ [$Hpre] as %s %ok ⟨-, #HC, #HM, -⟩
  iapply HΦ
  iframe HC HM

end proof

end EtcdGrove
end Perennial
