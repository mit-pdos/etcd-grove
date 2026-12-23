/-
**What closing clientv3's client needs** (#102 item 12, 2026-12-22): the predicate `Client.Close.spec` takes,
`clientCloseAt`, which `newClient` proves of the client it built (it closes it itself when the token's fetch
fails) and `isNewClient` carries (`isNewClient_close`), so that whoever holds a client may close it. Everything
in it is persistent: `Close` may be called again, and while the client's loops, watches and calls run. Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvWatcherCore
public import Proof.go_etcd_io.etcd.client.v3.InvLessor

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The client `c` can be closed** (persistent): its context and its cancel function, its `Watcher` (a
`*watcher`, with no fact about a server, `isClientWatcherCore`), its `Lease` (a `*lessor`, `lessorCloseAt`) and
its connection (grpc's `grpcConn`), read-only. -/
def clientCloseAt (c : Loc) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗
    (∃ cf : GoFunc, clientF c go!"cancel" ↦□ cf ∗ cancelAny (GF := GF) cf) ∗
    (∃ (cx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
      clientF c go!"ctx" ↦□ GoInterface.ok cx ∗ context.isContext cx cd) ∗
    (∃ (w : Loc) (V : WEnv GF), clientF c go!"Watcher" ↦□ GoInterface.ok (watcherIfaceOf w) ∗
      isClientWatcherCore V w) ∗
    (∃ l : Loc, clientF c go!"Lease" ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #l : GoInterface) ∗
      lessorCloseAt l) ∗
    (∃ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
        (Ok : IProp GF → Prop),
      clientF c go!"conn" ↦□ conn ∗ grpcConn conn addrs ics dopts Ok))

instance clientCloseAt_persistent (c : Loc) : Persistent (clientCloseAt (GF := GF) c) := by
  unfold clientCloseAt; infer_instance

end defs

end EtcdGrove
end Perennial
