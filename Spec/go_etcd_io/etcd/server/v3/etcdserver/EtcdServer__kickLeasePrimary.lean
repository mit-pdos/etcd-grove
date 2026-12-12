/-
`s.kickLeasePrimary()`: a non-blocking send on `leasePrimaryKickC` (if not nil).
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary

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

/-- **`s.kickLeasePrimary()`**, any goroutine, at the server's wake-up channel (`srvLeaseConfInv`: never
closed, so the send never panics): it returns. (#90 S7b, pg40; coordinator-E #84 7601674157) At the server's KV
names `γk` (`srvLeaseConfInv γk`'s confirmations; the wake-up channel is all the send uses). -/
abbrev EtcdServer.kickLeasePrimary.spec : Prop :=
  ∀ (s : Loc) (γk : KVNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseConfInv γk s }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"kickLeasePrimary")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
