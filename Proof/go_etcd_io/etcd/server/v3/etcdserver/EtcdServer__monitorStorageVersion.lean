/-
The trust boundary: `(*EtcdServer).monitorStorageVersion()` (`server.go`) (names-only; etcd-grove#94 N3: an `opaque` body, the axiom `implOk` over it, `ImplOk.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__monitorStorageVersion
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

/-- `EtcdServer.monitorStorageVersion.spec` from its trust-boundary axiom `EtcdServer.monitorStorageVersion.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N3, 2026-12-15; until then this was the axiom). -/
theorem EtcdServer.monitorStorageVersion.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.os.Assumptions] : EtcdServer.monitorStorageVersion.spec (GF := GF) (hG := hG) := by
  intro on s E ρ γp r
  wp_start as Hpre
  wp_apply (EtcdServer.monitorStorageVersion.implOk on s E ρ γp r) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
