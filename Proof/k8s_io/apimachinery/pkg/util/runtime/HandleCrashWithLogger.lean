/-
The trust boundary: `Spec/k8s_io/apimachinery/pkg/util/runtime/HandleCrashWithLogger.lean`. Lean-first.
-/
module

public import Spec.k8s_io.apimachinery.pkg.util.runtime.HandleCrashWithLogger
public import Proof.k8s_io.apimachinery.pkg.util.runtime.ImplOkWitness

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
variable [package_sem : _root_.Perennial.k8s_io.apimachinery.pkg.util.runtime.Assumptions]

/-- `utilruntime.HandleCrashWithLogger.spec` from its trust-boundary axiom `utilruntime.HandleCrashWithLogger.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem utilruntime.HandleCrashWithLogger.wp_proof : utilruntime.HandleCrashWithLogger.spec (GF := GF) (hG := hG) := by
  unfold utilruntime.HandleCrashWithLogger.spec
  simp only [func_unfold]
  exact utilruntime.HandleCrashWithLogger.implOk

end proof

end EtcdGrove
end Perennial
