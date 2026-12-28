/-
The trust boundary: `(*authStore).AuthInfoFromTLS` (names only: `credentials.TLSInfo` and the
x509 chains are axiomatized types; `peer.FromContext`, `metadata.FromIncomingContext`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__AuthInfoFromTLS
public import Proof.go_etcd_io.etcd.server.v3.auth.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `auth.authStore.AuthInfoFromTLS.spec` from its trust-boundary axiom
`auth.authStore.AuthInfoFromTLS.implOk` (`ImplOk.lean`) on the body the `Assumptions` pin the entry to
(etcd-grove#94 N7, 2026-12-15; until then this was the axiom). -/
theorem auth.authStore.AuthInfoFromTLS.wp_proof : auth.authStore.AuthInfoFromTLS.spec (GF := GF) (hG := hG) := by
  intro st R M ctx
  wp_start as Hpre
  wp_apply (auth.authStore.AuthInfoFromTLS.implOk st R M ctx) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
