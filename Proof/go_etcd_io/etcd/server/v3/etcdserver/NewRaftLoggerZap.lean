/-
The trust boundary: `NewRaftLoggerZap` (names-only; premises to axioms, item C, 2026-11-24); see the
spec file for the statement and why it is true.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewRaftLoggerZap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOkWitness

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `NewRaftLoggerZap.spec` from its trust-boundary axiom `NewRaftLoggerZap.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N3, 2026-12-15; until then this was the axiom). -/
theorem NewRaftLoggerZap.wp_proof : NewRaftLoggerZap.spec (GF := GF) (hG := hG) := by
  unfold NewRaftLoggerZap.spec
  simp only [func_unfold]
  exact NewRaftLoggerZap.implOk

end proof

end EtcdGrove
end Perennial
