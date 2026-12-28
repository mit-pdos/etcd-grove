/-
**Witnesses of auth's `implOk` axioms** (etcd-grove#94 N7, 2026-12-15): `X.implSpec` of a concrete model
body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
- `newTokenProviderJWT`: the model returns `(nil, nil)` (the post states nothing of the pair).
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

/-- `newTokenProviderJWT`'s model: it returns `(nil, nil)`. -/
theorem auth.newTokenProviderJWT.implOk_witness :
    auth.newTokenProviderJWT.implSpec (GF := GF) (hG := hG)
      (λ: "lg", λ: "m", (Val (PairV #null #GoInterface.nil)) : val) := by
  intro lg m mm
  wp_start as _
  iapply HΦ
  itrivial

end witnesses

end EtcdGrove
end Perennial
