/-
**Witnesses of `k8s.io/apimachinery/pkg/util/runtime`'s `implOk` axioms** (etcd-grove#94 N9b, 2026-12-15): `X.implSpec` of a concrete
model body, proved in every semantics instance with Lean's three axioms only, so that reading the opaque
`X.impl` as the model turns the axiom into a theorem (coordinator-E 7742304004, 7742502006).
`HandleCrashWithLogger`: the model returns, as the real one does with no panic in flight (`recover()` is `nil`, `runtime.go:91`).
-/
module

public import Proof.k8s_io.apimachinery.pkg.util.runtime.ImplOk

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

/-- `HandleCrashWithLogger`'s model with no panic in flight (`recover()` is `nil`): it returns. -/
theorem utilruntime.HandleCrashWithLogger.implOk_witness :
    utilruntime.HandleCrashWithLogger.implSpec (GF := GF) (hG := hG) (λ: "l", λ: "hs", #() : val) := by
  intro l hs
  wp_start
  iapply HΦ
  ipureintro; trivial

end witnesses

end EtcdGrove
end Perennial
