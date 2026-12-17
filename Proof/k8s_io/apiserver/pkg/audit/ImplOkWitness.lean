/-
**Witnesses of `k8s.io/apiserver/pkg/audit`'s `implOk` axioms** (etcd-grove#94 N9b, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
`GetAuditIDTruncated`: the model returns `""`, as the real one does for a context with no audit ID (`context.go:409`).
-/
module

public import Proof.k8s_io.apiserver.pkg.audit.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `GetAuditIDTruncated`'s model: `""`, what the real one returns for a context without an audit ID. -/
theorem audit.GetAuditIDTruncated.implOk_witness :
    audit.GetAuditIDTruncated.implSpec (GF := GF) (hG := hG) (λ: "ctx", #(go!"") : val) := by
  intro ctx
  wp_start
  iapply HΦ
  ipureintro; trivial

end witnesses

end EtcdGrove
end Perennial
