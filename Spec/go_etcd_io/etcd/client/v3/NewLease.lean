/-
`clientv3.NewLease(c)` (`client/v3/lease.go`; item 5: `newClient` calls it; with its body since
item 1, the client lease). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `NewLease(c)` of a client `New` builds (its connection `conn`, call options, configuration and
logger, read-only: `clientCoreAt`, `clientKVAtS`):
`NewLeaseFromLeaseClient(RetryLeaseClient(c), c, c.cfg.DialTimeout + time.Second)`, a `*lessor`
over the connection (`lessorAtS`) that can be closed (`lessorCloseAt`), as a `Lease` (the auth plan's C1, 2026-10-28: without the connection's fact, which `newClient` attaches once
the client is ready, `InvClientAuth.lean`). -/
abbrev NewLease.spec : Prop :=
  ∀ (c conn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientCoreAt c ∗
      clientKVAtS c conn }}
    (App (Val (@! go_etcd_io.etcd.client.v3.NewLease)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ l : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #l⌝ ∗
      lessorAtS l conn ∗ lessorCloseAt l }}

end spec

end EtcdGrove
end Perennial
