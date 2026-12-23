/-
**Witnesses of auth's `implOk` axioms** (etcd-grove#94 N7, 2026-12-15): `X.implSpec` of a concrete model
body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `redactToken`: the model returns the empty string (the post asks only for some string).
- `newTokenProviderJWT`: the model returns `(nil, nil)` (the post states nothing of the pair).
- `AuthInfoFromTLS`: the model returns `nil`, the real method's result whenever the peer is not a TLS
  peer, which `peer.peerCtxOk` makes every peer (`AuthInfo` nil or insecure's `info`); `authInfoRO nil`
  is its left disjunct.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `redactToken`'s model: it returns `""`. -/
theorem auth.redactToken.implOk_witness :
    auth.redactToken.implSpec (GF := GF) (hG := hG) (λ: "token", #(go!"") : val) := by
  intro token
  wp_start as _
  iapply HΦ
  itrivial

/-- `newTokenProviderJWT`'s model: it returns `(nil, nil)`. -/
theorem auth.newTokenProviderJWT.implOk_witness :
    auth.newTokenProviderJWT.implSpec (GF := GF) (hG := hG)
      (λ: "lg", λ: "m", (Val (PairV #null #GoInterface.nil)) : val) := by
  intro lg m mm
  wp_start as _
  iapply HΦ
  itrivial

end witnesses

section tls
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- `AuthInfoFromTLS`'s model: it returns `nil`. -/
theorem auth.authStore.AuthInfoFromTLS.implOk_witness :
    auth.authStore.AuthInfoFromTLS.implSpec (GF := GF) (hG := hG)
      (λ: "as", λ: "ctx", #null : val) := by
  intro st R M ctx
  wp_start as _
  iapply HΦ
  unfold authInfoRO
  isplitl <;> (ileft; ipureintro; rfl)

end tls

end EtcdGrove
end Perennial
