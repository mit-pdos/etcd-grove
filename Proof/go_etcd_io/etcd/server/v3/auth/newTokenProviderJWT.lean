/-
The trust boundary: `auth.newTokenProviderJWT(lg, optMap)` (`jwt.go`): names-only (its options'
and keys' parsing: `crypto`, `golang-jwt`). Lean-first (no Rocq counterpart); the auth plan's E2g
(2026-10-25), in place of `NewTokenProvider`'s axiom: why the statement is true of the Go code is in
its spec's docstring.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.newTokenProviderJWT
public import Proof.go_etcd_io.etcd.server.v3.auth.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `auth.newTokenProviderJWT.spec` from its trust-boundary axiom `auth.newTokenProviderJWT.implOk`
(`ImplOk.lean`) on the body the `Assumptions` pin the entry to (etcd-grove#94 N7, 2026-12-15; until then
this was the axiom). -/
theorem auth.newTokenProviderJWT.wp_proof : auth.newTokenProviderJWT.spec (GF := GF) (hG := hG) := by
  unfold auth.newTokenProviderJWT.spec
  simp only [func_unfold]
  exact auth.newTokenProviderJWT.implOk

end proof

end EtcdGrove
end Perennial
