/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver`, in namespace
`go_etcd_io.etcd.server.v3.etcdserver` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver.toml`): its two `init` functions that publish `expvar`
variables, which the models skip (etcd-grove#39, 2026-11-23); and its first `init` (`metrics.go`, the
metrics' registration), as an `opaque` body (etcd-grove#94, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `etcdserver`'s first `init` (etcd fork `8b012706e4ed`, `metrics.go:167`):

```go
func init() {
	prometheus.MustRegister(hasLeader)
	prometheus.MustRegister(isLeader)
	prometheus.MustRegister(leaderChanges)
	prometheus.MustRegister(heartbeatSendFailures)
	prometheus.MustRegister(applySnapshotInProgress)
	prometheus.MustRegister(proposalsCommitted)
	prometheus.MustRegister(proposalsApplied)
	prometheus.MustRegister(proposalsPending)
	prometheus.MustRegister(proposalsFailed)
	prometheus.MustRegister(requestDurationSec)
	prometheus.MustRegister(leaseExpired)
	prometheus.MustRegister(currentVersion)
	prometheus.MustRegister(currentGoVersion)
	prometheus.MustRegister(serverID)
	prometheus.MustRegister(serverFeatureEnabled)
	prometheus.MustRegister(learnerPromoteSucceed)
	prometheus.MustRegister(learnerPromoteFailed)
	prometheus.MustRegister(fdUsed)
	prometheus.MustRegister(fdLimit)

	currentVersion.With(prometheus.Labels{
		"server_version": version.Version,
	}).Set(1)
	currentGoVersion.With(prometheus.Labels{
		"server_go_version": goruntime.Version(),
	}).Set(1)
}
```

Not translated (`goruntime.Version` is not in Perennial's `runtime`).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/Init.lean`): given the 19 metrics'
collectors in their variables and the rights to register their IDs, which it consumes, it returns.
That axiom has a model: read this constant as `init_0_implOk_model` (the 19 registrations, same file)
and it is the theorem `init_0_implOk_witness`. Until 2026-12-15 the init was names-only and the axiom
`initFuncsOk` was about `@! init.«0»` with a `{True}` pre, which consumed no right (etcd-grove#94; audit
B1, #39). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

/-- `etcdserver`'s second `init` (etcd `edc800c6f262`, `raft.go:55`):

```go
func init() {
	expvar.Publish("raft.status", expvar.Func(func() any {
		raftStatusMu.Lock()
		defer raftStatusMu.Unlock()
		if raftStatus == nil {
			return nil
		}
		return raftStatus()
	}))
}
```

`expvar.Publish` adds the closure to `expvar`'s registry under the name, under the registry's lock; it
panics only if the name is already registered ("Reuse of exported var name"), and `"raft.status"` is
published once, here (no other package of etcd or its dependencies publishes it, and Go runs a
package's `init` once). Building the closure calls nothing. The closure runs only when the registry is
read and the variable formatted (`expvar.Do`, `(Func).String`): by `expvar`'s HTTP handler on
`http.DefaultServeMux` (`/debug/vars`) and by etcd's `etcdhttp.HandleDebug` (registered by `embed`).
Neither is translated, and no translated code or example serves either mux, so no verified execution
runs the closure; `expvar` itself is not translated (not in the package's goose imports). The model
does nothing (until 2026-11-23 the trust-boundary axiom `initFuncsOk` said it returns). The package's
fact keeps `raftStatusMu`'s invariant (`∃ f, raftStatus ↦ f`) as if the closure could take the lock. -/
def init.«1».impl : val :=
  λ: <>, #()

/-- `etcdserver`'s third `init` (etcd `edc800c6f262`, `server.go:128`):

```go
func init() {
	expvar.Publish(
		"file_descriptor_limit",
		expvar.Func(
			func() any {
				n, _ := runtime.FDLimit()
				return n
			},
		),
	)
}
```

As `init.«1»`: `expvar.Publish` panics only on a name already registered, and
`"file_descriptor_limit"` is published once, here; the closure (`runtime.FDLimit`, a `getrlimit`) runs
only when the registry is read, which no translated code or example does, and it touches no state of
the translated code. The model does nothing (until 2026-11-23 the trust-boundary axiom `initFuncsOk`
said it returns). -/
def init.«2».impl : val :=
  λ: <>, #()

/-! ### The names-only functions and methods etcd's axioms speak of (etcd-grove#94 N3, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold (ptr EtcdServer)`). **Not models**: the
claim made about each is its trust-boundary axiom `X.implOk`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean`). -/

/-- `server.go:2273-2293` `func (s *EtcdServer) monitorClusterVersions()`: until `s.stopping`, on each
first commit of a term or `monitorVersionInterval`, the leader runs `serverversion.NewMonitor(lg,
NewServerVersionAdapter(s)).UpdateClusterVersionIfNeeded()`. Claim: `EtcdServer.monitorClusterVersions.implOk`. -/
opaque EtcdServer.monitorClusterVersions.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:2296-2309` `func (s *EtcdServer) monitorStorageVersion()`: until `s.stopping`, on each
`monitorVersionInterval` or cluster version change, `monitor.UpdateStorageVersionIfNeeded()`. Claim:
`EtcdServer.monitorStorageVersion.implOk`. -/
opaque EtcdServer.monitorStorageVersion.impl [GooseExts] [GoGlobalContext] : val

/-- `v3_server.go:198-274` `func (s *EtcdServer) rangeStream(ctx context.Context, r *pb.RangeRequest, rs
pb.KV_RangeStreamServer) error`: the range in pages (`adjustChunkLimit`), each sent by `rs.Send`. Claim:
`EtcdServer.rangeStream.implOk`. -/
opaque EtcdServer.rangeStream.impl [GooseExts] [GoGlobalContext] : val

/-- `v3_server.go:637-667` `func (s *EtcdServer) leaseTimeToLive(ctx context.Context, r
*pb.LeaseTimeToLiveRequest) (*pb.LeaseTimeToLiveResponse, error)`: the leader's lessor answers; a follower
forwards to the leader over HTTP (`leasehttp.TimeToLiveHTTP`). Claims: `EtcdServer.leaseTimeToLive.implOk`,
`EtcdServer.leaseTimeToLive.implOk_peerProto` (narrow R1, 2026-12-21: the same without `leasePeersOk`). -/
opaque EtcdServer.leaseTimeToLive.impl [GooseExts] [GoGlobalContext] : val

/-- `bootstrap.go:343` (the fork's pin) `func bootstrapExistingClusterNoWAL(cfg config.ServerConfig, prt
http.RoundTripper) (*bootstrappedCluster, error)`: `bootstrapCluster`'s branch for a member joining an existing
cluster without a WAL (`bwal == nil && !cfg.NewCluster`, `bootstrap.go:328`): `cfg.VerifyJoinExisting()`, the local cluster from the
initial map, the existing cluster fetched from the other members' peer URLs (`GetClusterFromRemotePeers`, HTTP), its
validation against the local one (`membership.ValidateClusterAndAssignIDs`), the version check against the running
members (`isCompatibleWithCluster`, HTTP), the learner bound, and the record. Not translated: `VerifyJoinExisting`,
`ValidateClusterAndAssignIDs`, `GetClusterFromRemotePeers` and `isCompatibleWithCluster` are names only.
**An `opaque` body, not a model**: nothing here says what it does, and nothing is claimed about it (no axiom names
it; a proof of the joining branch would state what it relies on). The `Assumptions` pin the table entry to it
(etcd-grove#94 pinC boot, 2026-12-16; until then names-only, a translate-closure row of `bootstrapCluster`). -/
opaque bootstrapExistingClusterNoWAL.impl [GooseExts] [GoGlobalContext] : val

/-- `bootstrap.go:770` (the fork's pin) `func (wal *bootstrappedWAL) NewConfigChangeEntries() []*raftpb.Entry`:
`serverstorage.CreateConfigChangeEnts` of the node ids `serverstorage.GetEffectiveNodeIDsFromWALEntries` finds in the
snapshot and the WAL's entries, this member's id, and the hard state's term and commit (`server/storage/util.go`);
`bootstrapWALFromSnapshot` calls it only under `cfg.ForceNewCluster`. Not translated: both callees are names only
(JSON-encoded `ConfChange` entries). **An `opaque` body, not a model**: nothing here says what it does, and nothing
is claimed about it. The `Assumptions` pin the table entry to it (etcd-grove#94 pinC boot, 2026-12-16; until then
names-only, a translate-closure row of `bootstrapWALFromSnapshot`). -/
opaque bootstrappedWAL.NewConfigChangeEntries.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver

end Perennial
