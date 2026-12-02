/-
`(*bootstrappedCluster).databaseFileMissing(s)` (`bootstrap.go`, at the etcd pin), with its body since the
bootstrap restart's S0 (2026-11-29, #34's plan). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`c.databaseFileMissing(s)`**: `c.cl.Version() != nil && !c.cl.Version().LessThan(3.0.0) &&
!s.backend.beExist`. The cluster's version is whatever its lock holds (`clusterVersionMono`), read
twice with the apply thread's share of the version slot lent (`membership.rcVerApp`, given back: AR-8,
2026-12-02; until then a monotone witness, `nil` until known, then not), so that the second read is not
`nil` when the first was not; the result is pinned only through the backend: **false when the
backend's file existed** (`beExist`), the restart's case. -/
abbrev bootstrappedCluster.databaseFileMissing.spec : Prop :=
  ∀ (c s : Loc) (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (dq dqs dqb : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ clusterVersionMono bc.cl' ∗
      membership.rcVerApp bc.cl' }}
    (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"databaseFileMissing"))
      (Val #s))
  {{ (b : Bool), RET #b; c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      membership.rcVerApp bc.cl' ∗ ⌜bk.beExist' = true → b = false⌝ }}

end spec

end EtcdGrove
end Perennial
