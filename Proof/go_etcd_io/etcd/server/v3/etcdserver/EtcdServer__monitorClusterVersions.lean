/-
The trust boundary: `(*EtcdServer).monitorClusterVersions()` (`server.go`) (names-only; etcd-grove#94 N3: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorClusterVersions
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `EtcdServer.monitorClusterVersions.spec` from its trust-boundary axiom `EtcdServer.monitorClusterVersions.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N3, 2026-12-15; until then this was the axiom). -/
theorem EtcdServer.monitorClusterVersions.wp_proof [_root_.Perennial.context.Assumptions] : EtcdServer.monitorClusterVersions.spec (GF := GF) (hG := hG) := by
  intro on s E ρ
  wp_start as Hpre
  wp_apply (EtcdServer.monitorClusterVersions.implOk on s E ρ) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
