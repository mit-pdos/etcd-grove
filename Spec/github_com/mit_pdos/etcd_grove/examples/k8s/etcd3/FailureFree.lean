/- Lean-first (no Rocq counterpart).

`FailureFree(ops)` (`export.go`, K8-8): `failureFree(ops)` exported for the distributed driver (`RunStore`);
`failureFree`'s spec.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.RealMS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI k8s_correctness
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- See the file header. -/
abbrev FailureFree.spec : Prop :=
  ∀ (sl : GoSlice) (ops : List github_com.anishathalye.porcupine.Operation) (dq : DFrac),
  (∀ o ∈ ops, ∃ x y, o.Input' = boxIn x ∧ o.Output' = boxOut y) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 ∗ sl ↦*{dq} ops }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.FailureFree)) (Val #sl))
  {{ (b : Bool), RET #b; sl ↦*{dq} ops ∗
      ⌜b = true ↔ ∀ o ∈ ops, ∀ x y, o.Input' = boxIn x → o.Output' = boxOut y → okOut x y = true⌝ }}

end spec

end k8s_etcd3
end EtcdGrove
end Perennial
