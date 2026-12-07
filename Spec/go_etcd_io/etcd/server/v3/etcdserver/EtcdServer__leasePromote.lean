/-
`s.leasePromote(index)`: under `leasePrimaryMu`, the lessor's `Promote(D)` and `leaseClaimMine` to
`index`; then `kickLeasePrimary`.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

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

/-- **`s.leasePromote(index)`**, at the server's lease-primary fields and its lessor (`lessorOk`, whose
`Promote` borrows the caller's thread token): it returns the token. -/
abbrev EtcdServer.leasePromote.spec : Prop :=
  ∀ (s : Loc) (γcl : GName) (lg on : Bool) (l : GoInterface) (index : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl ∗ srvLeaseConfInv s ∗ srvLessorAddr s ↦□ l ∗ lessorOk lg on l ∗
      threadTok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leasePromote")) (Val #index))
  {{ RET #(); threadTok }}

end spec

end EtcdGrove
end Perennial
