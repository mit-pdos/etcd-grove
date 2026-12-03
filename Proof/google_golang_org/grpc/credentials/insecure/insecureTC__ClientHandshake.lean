/-
The proof of `insecureTC.ClientHandshake`
(`Spec/google_golang_org/grpc/credentials/insecure/insecureTC__ClientHandshake.lean`), over its
translated body.
-/
module

public import Spec.google_golang_org.grpc.credentials.insecure.insecureTC__ClientHandshake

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

theorem insecure.insecureTC.ClientHandshake.wp_proof :
    insecure.insecureTC.ClientHandshake.spec (GF := GF) (hG := hG) := by
  intro c ctx authority conn
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
