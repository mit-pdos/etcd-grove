/-
The trust boundary: `(*DaemonSet).DeepCopyObject()` (`zz_generated.deepcopy.go`, names only). A deep
copy: fresh cells for every pointer, slice and map the value reaches, the basic values copied, a
`time.Time`'s `*Location` shared (`metav1.Time.DeepCopyInto` is `*out = *in`). The deep values
(`Proof/k8s_io/api/Deep.lean`) are generated from the same type definitions; what they do not own
(an `intstr.IntOrString`, a `Quantity`, `RawExtension.Object`) is required nil or not owned (a
pointer to a `Quantity` or a `FieldsV1` nil), which
`DeepCopy` keeps (`if in.X != nil`). Lean-first (no Rocq counterpart).

Not proved yet: `etc/gen-k8s-deep.py` proves the deep copies of the structs this object reaches
(`Proof/k8s_io/api/DeepCopy/`) but its template's `PodSpec` reaches `ProbeHandler` and `LifecycleHandler` (see
`Pod__DeepCopyObject.lean`: gap C5 and goose's guard R4), and `RollingUpdateDaemonSet` copies its
`*IntOrString`s (`MaxUnavailable`, `MaxSurge`, which the model sets), never owned (gap C5).
-/
module

public import Spec.k8s_io.api.apps.v1.DaemonSet__DeepCopyObject
public import Proof.k8s_io.api.apps.v1.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace appsv1

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.api.apps.v1.Assumptions]

/-- `DaemonSet.DeepCopyObject.spec` from its trust-boundary axiom `DaemonSet.DeepCopyObject.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9b, 2026-12-15; until then this was the axiom). -/
theorem DaemonSet.DeepCopyObject.wp_proof : DaemonSet.DeepCopyObject.spec (GF := GF) (hG := hG) := by
  intro l v dq d
  wp_start as Hpre
  wp_apply (DaemonSet.DeepCopyObject.implOk l v dq d) $$ [$Hpre]
  iexact HΦ

end proof

end appsv1
end EtcdGrove
end Perennial
