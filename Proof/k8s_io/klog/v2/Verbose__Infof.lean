/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `klog.Verbose.Infof` (see its spec).
-/
module

public import Spec.k8s_io.klog.v2.Verbose__Infof
public import Proof.k8s_io.klog.v2.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `klog.Verbose.Infof.spec` from its trust-boundary axiom `klog.Verbose.Infof.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem klog.Verbose.Infof.wp_proof : klog.Verbose.Infof.spec (GF := GF) (hG := hG) := by
  intro v f args xs dq
  wp_start as Hpre
  wp_apply (klog.Verbose.Infof.implOk v f args xs dq) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
