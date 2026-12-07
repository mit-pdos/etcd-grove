/-
`s.loadLeaseClaim(be)`: `leaseClaimLatest` from the backend's claim record
(`schema.ReadLeasePrimaryClaim(be.ReadTx())`), and the lessor demoted unless that claim is its own.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.loadLeaseClaim(be)`** (`NewServer`, `applySnapshot`), at the server's claim fields and its lessor
(`lessorOk`), with a backend `be` whose `ReadTx()` is a meta reader for the caller's reader token `RT`
(`metaReadTxAny`, as `DetectSchemaVersion`'s): it returns the token. -/
abbrev EtcdServer.loadLeaseClaim.spec : Prop :=
  ∀ (s : Loc) (lg on : Bool) (l : GoInterface) (bi : GoInterfaceOk) (RT : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk lg on l ∗ RT ∗
      □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); metaReadTxAny rt RT }}) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"loadLeaseClaim")) (Val #(GoInterface.ok bi)))
  {{ RET #(); RT }}

end spec

end EtcdGrove
end Perennial
