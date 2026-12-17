/-
**Witness of `k8s.io/utils/trace`'s `implOk` axiom** (etcd-grove#94 N9a, 2026-12-15): `implSpec` of a concrete model
body, proved in every semantics instance with Lean's three axioms only (coordinator-E 7742304004, 7742502006).
`LogIfLong`'s model returns.
-/
module

public import Proof.k8s_io.utils.trace.ImplOk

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
variable [package_sem : k8s_io.utils.trace.Assumptions]

/-- `LogIfLong`'s model: it returns. -/
theorem trace.Trace.LogIfLong.implOk_witness :
    trace.Trace.LogIfLong.implSpec (GF := GF) (hG := hG) (λ: "t", λ: "d", #() : val) := by
  intro t d
  wp_start
  iapply HΦ
  itrivial

end witnesses

end EtcdGrove
end Perennial
