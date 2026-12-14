/-
`s.leaseDemote()`: under `leasePrimaryMu`, `leaseClaimMine` to 0 and the lessor's `Demote`.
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

/-- **`s.leaseDemote()`**, any goroutine, at the server's claim fields and its lessor (`lessorOk`, whose
`Demote` returns): it returns. (#90 r36, ledger 2026-12-09 r36) The apply thread's half of the lessor's epoch, if the
caller holds it (`lessorEpochO l oγ`), given back, and that epoch ended (`lessorOk`'s `Demote`). -/
abbrev EtcdServer.leaseDemote.spec : Prop :=
  ∀ (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (oγ : Option (GName × Nat)) (γl0 : GName) (NX : Prop),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl γk γl0 ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l NX ∗
      lessorEpochO γk l oγ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"leaseDemote")) (Val #()))
  {{ RET #(); lessorEpochO γk l oγ ∗ ∀ (γl : GName) (ε : Nat), ⌜oγ = some (γl, ε)⌝ -∗ lease.epochEnded γl ε }}

end spec

end EtcdGrove
end Perennial
