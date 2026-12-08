/-
`s.confirmLeaseClaim(claim)`: a fresh read at `s.ctx`; if it succeeds and `claim` is still the latest
and this member's, a new confirmation swapped into `leaseConf`, the old one's `done` closed.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead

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

/-- **`s.confirmLeaseClaim(claim)`** (`leasePrimaryLoop`), at the reader's view of the server (which holds
the lease-primary fields and `s.ctx`), the configuration's tick fields and a reader slot of the read
loop's lock: it returns the slot (no double close: the swapped-out confirmation's close token is the
invariant's, `confPtrOk`). -/
abbrev EtcdServer.confirmLeaseClaim.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (et tm claim : w64) (au : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ isServerReadM au s E γr ∗ srvCfgFieldAddr s go!"ElectionTicks" ↦□ et ∗ srvCfgFieldAddr s go!"TickMs" ↦□ tm ∗ srvReadReader s γr }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"confirmLeaseClaim")) (Val #claim))
  {{ RET #(); srvReadReader s γr }}

end spec

end EtcdGrove
end Perennial
