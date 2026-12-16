/-
The trust boundary: `redactToken` (names only: `crypto/sha256`, `encoding/hex`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.redactToken
public import Proof.go_etcd_io.etcd.server.v3.auth.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `auth.redactToken.spec` from its trust-boundary axiom `auth.redactToken.implOk` (`ImplOk.lean`) on the
body the `Assumptions` pin the entry to (etcd-grove#94 N7, 2026-12-15; until then this was the axiom). -/
theorem auth.redactToken.wp_proof : auth.redactToken.spec (GF := GF) (hG := hG) := by
  unfold auth.redactToken.spec
  simp only [func_unfold]
  exact auth.redactToken.implOk

end proof

end EtcdGrove
end Perennial
