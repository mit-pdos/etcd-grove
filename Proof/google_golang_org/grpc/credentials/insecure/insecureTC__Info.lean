/-
The proof of `insecureTC.Info` (`Spec/google_golang_org/grpc/credentials/insecure/insecureTC__Info.lean`),
over its translated body.
-/
module

public import Spec.google_golang_org.grpc.credentials.insecure.insecureTC__Info

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.credentials.insecure.Assumptions]

theorem insecure.insecureTC.Info.wp_proof :
    insecure.insecureTC.Info.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
