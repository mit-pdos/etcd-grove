/-
The trust boundary: `(*EtcdServer).rangeStream` (names only; auth-mediation M3, option (B), the user's
choice 2026-11-21): the pages of a streamed range, sent on the stream it is given, each chunk of the
range under the caller's check. Reviewed independently: `notes/axiom-review/rangestream.md`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__rangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- `EtcdServer.rangeStream.spec` from its trust-boundary axiom `EtcdServer.rangeStream.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N3, 2026-12-15; until then this was the axiom). -/
theorem EtcdServer.rangeStream.wp_proof [_root_.Perennial.context.Assumptions] [_root_.Perennial.errors.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.lease.Assumptions] [_root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [_root_.Perennial.os.Assumptions] : EtcdServer.rangeStream.spec (GF := GF) (hG := hG) := by
  intro s E ρ γr ctx cd t te r o rs Ψ Ξ
  wp_start as Hpre
  wp_apply (EtcdServer.rangeStream.implOk s E ρ γr ctx cd t te r o rs Ψ Ξ) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
