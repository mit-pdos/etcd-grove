/-
**etcd's client of itself** (`v3client.New`, `server/etcdserver/api/v3client/v3client.go`; real start-up P9): a
`*clientv3.Client` with no connection whose API objects call the member's own service objects through
`grpcproxy/adapter`. Lean-first (no Rocq counterpart).

`v3client.inProcClient c s C` is what the constructors leave: each API field of the client, down to the service object it
calls, with that object's own predicate (`quotaKVServerAt`, ...), at the server's configuration `C` (`grpcCfgOk`).

**What it does not say**: that a call on the client answers. The adapters' methods are not specified, and
`lockClientOk`, `unlockKVOk` and `electionClientOk`, what the Lock and Election handlers need of their client
(`v3lock/Defs.lean`, `v3election/Defs.lean`), do not follow from it. `embed.serveCtx.serve` needs only the
constructors: it hands the client to `v3election.NewElectionServer` and `v3lock.NewLockServer`, which store it and
read nothing. The client is read when a client of the server calls Lock, Unlock, Campaign, Proclaim, Leader, Observe
or Resign, and no program of a deployment can: a call is only provable at a name of the address's service table, where
these names are not (`Proof/google_golang_org/grpc/RegisterMore.lean`). A deployment that serves those methods needs
the handlers' contracts, and so the adapters' specs.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvGrpcStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvCluster
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.proxy.grpcproxy go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3client.Assumptions]

/-- The service object of type `*T` at `p`, as an interface value. -/
abbrev v3client.ptrIface (T : go.GoType) (p : Loc) : GoInterface := interface.mkOk (go.GoType.PointerType T) #p

/-- The client's `KV`: a `*kv` over the adapter over the `*quotaKVServer` of `s`. -/
def v3client.kvField (c s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(∃ (k a q p : Loc) (cid mid : w64),
    clientF c go!"KV" ↦□ v3client.ptrIface go_etcd_io.etcd.client.v3.kv.ty k ∗
    kvOver k (v3client.ptrIface adapter.kvs2kvc.ty a) slice.nil ∗
    structFieldRef adapter.kvs2kvc go!"kvs" a ↦□ v3client.ptrIface v3rpc.quotaKVServer.ty q ∗
    v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType v3rpc.kvServer.ty, #p⟩ s ∗ v3rpc.kvServerIs p s C.A cid mid C.n)

/-- The client's `Lease`: a `*lessor` over the adapter over the `*quotaLeaseServer` of `s`; it can be closed. -/
def v3client.leaseField (c s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(∃ (l a q p : Loc) (cid mid : w64),
    clientF c go!"Lease" ↦□ v3client.ptrIface go_etcd_io.etcd.client.v3.lessor.ty l ∗
    lessorOver l (v3client.ptrIface adapter.ls2lc.ty a) slice.nil ∗ lessorCloseAt l ∗
    structFieldRef adapter.ls2lc go!"leaseServer" a ↦□ v3client.ptrIface v3rpc.quotaLeaseServer.ty q ∗
    v3rpc.quotaLeaseServerAt q ⟨go.GoType.PointerType v3rpc.LeaseServer.ty, #p⟩ s ∗
    v3rpc.leaseServerAt p s C.A cid mid)

/-- The client's `Watcher`: `v3client`'s `*watchWrapper` of a new `*watcher` over the adapter over the `*watchServer`
of `s` (owned: no stream yet, `watcherOver`). -/
def v3client.watcherField (c s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(∃ (ww w lg a p lg' : Loc) (cid mid : w64),
    clientF c go!"Watcher" ↦□ v3client.ptrIface go_etcd_io.etcd.server.v3.etcdserver.api.v3client.watchWrapper.ty ww ∗
    structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3client.watchWrapper go!"Watcher" ww ↦□ GoInterface.ok (client.watcherIfaceOf w) ∗
    watcherOver w (v3client.ptrIface adapter.ws2wc.ty a) slice.nil lg ∗
    structFieldRef adapter.ws2wc go!"wserv" a ↦□ v3client.ptrIface v3rpc.watchServer.ty p ∗
    v3rpc.isWatchServer p ⟨s, C.E, C.wsl, C.tag, cid, mid, lg', C.m + W64 (512 * 1024)⟩)

/-- The client's `Maintenance`: a `*maintenance` over the adapter over an `*authMaintenanceServer` (of which
`NewMaintenanceServer.spec` says only its type). -/
def v3client.maintenanceField (c : Loc) : IProp GF :=
  iprop(∃ (m a p : Loc),
    clientF c go!"Maintenance" ↦□ v3client.ptrIface go_etcd_io.etcd.client.v3.maintenance.ty m ∗
    maintenanceOver m (v3client.ptrIface adapter.mts2mtc.ty a) slice.nil ∗
    structFieldRef adapter.mts2mtc go!"mts" a ↦□ v3client.ptrIface v3rpc.authMaintenanceServer.ty p)

/-- The client's `Cluster`: a `*cluster` over the adapter over the `*ClusterServer` of `s`. -/
def v3client.clusterField (c s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(∃ (m a p : Loc),
    clientF c go!"Cluster" ↦□ v3client.ptrIface go_etcd_io.etcd.client.v3.cluster.ty m ∗
    clusterOver m (v3client.ptrIface adapter.cls2clc.ty a) slice.nil ∗
    structFieldRef adapter.cls2clc go!"cls" a ↦□ v3client.ptrIface v3rpc.ClusterServer.ty p ∗
    v3rpc.clusterServerIs p s C.c)

/-- The client's `Auth`: an `*authClient` over the adapter over the `*AuthServer` of `s`. -/
def v3client.authField (c s : Loc) : IProp GF :=
  iprop(∃ (m a p : Loc),
    clientF c go!"Auth" ↦□ v3client.ptrIface go_etcd_io.etcd.client.v3.authClient.ty m ∗
    authOver m (v3client.ptrIface adapter.as2ac.ty a) slice.nil ∗
    structFieldRef adapter.as2ac go!"as" a ↦□ v3client.ptrIface v3rpc.AuthServer.ty p ∗
    v3rpc.authServerIs p s)

/-- **etcd's client `c` of the server `s`** (see the file header, and there what it does not say). -/
def v3client.inProcClient (c s : Loc) (C : v3rpc.GrpcCfg GF) : IProp GF :=
  iprop(ctxClientCore c ∗ v3client.kvField c s C ∗ v3client.leaseField c s C ∗ v3client.watcherField c s C ∗
    v3client.maintenanceField c ∗ v3client.clusterField c s C ∗ v3client.authField c s)

end defs

end EtcdGrove
end Perennial
