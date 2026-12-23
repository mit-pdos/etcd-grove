/-
`c.Close()` (`client/v3/client.go`; the auth plan's E2d, 2026-10-25: a trust-boundary axiom until #102 item 12,
2026-12-22, which proves it over its body): what a program calls on the client it is done with, and `newClient`
on the client it built when the token's fetch fails (a client with a user name, `getToken`'s `Authenticate`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientClose

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`c.Close()`** on a client `clientv3.New` builds (`clientCloseAt`, persistent: called any number of times,
and while the client's calls, watches and keep-alives run): it cancels the client's context, closes its
`Watcher` (each stream closed and waited for) and its `Lease`, closes its connection, and returns, with some
error (`ContextError` of the connection's). (#102 item 12, 2026-12-22, ledger: until then `clientCoreAt c`,
which holds neither the cancel function nor the watcher and the lessor.) -/
abbrev Client.Close.spec : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientCloseAt c }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"Close"))
      (Val #()))
  {{ (err : GoInterface), RET #err; True }}

end spec

end EtcdGrove
end Perennial
