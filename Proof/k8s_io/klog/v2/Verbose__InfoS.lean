/-
The trust boundary (etcd-grove#94 N9a: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`) of `klog.Verbose.InfoS` (see its spec; T5-g, decided by etcd-grove-81 2026-11-15:
an axiom at k8s 7f-5a-P step 7, with the Go test `examples/premisefix/watcherctx/infos_test.go`).
-/
module

public import Spec.k8s_io.klog.v2.Verbose__InfoS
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

/-- `klog.Verbose.InfoS.spec` from its trust-boundary axiom `klog.Verbose.InfoS.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N9a, 2026-12-15; until then this was the axiom). -/
theorem klog.Verbose.InfoS.wp_proof : klog.Verbose.InfoS.spec (GF := GF) (hG := hG) := by
  intro v msg args xs dq hxs
  wp_start as Hpre
  wp_apply (klog.Verbose.InfoS.implOk v msg args xs dq hxs) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
