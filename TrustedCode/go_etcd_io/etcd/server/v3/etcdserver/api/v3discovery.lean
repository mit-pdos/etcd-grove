/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/v3discovery`, in namespace
`go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery.toml`): the functions goose `trusted` lists, each an
`opaque` body (etcd-grove#94 pinC boot, 2026-12-16).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

noncomputable section
section code

/-- `server/etcdserver/api/v3discovery/discovery.go:130` (the fork's pin)
`func JoinCluster(lg *zap.Logger, cfg *DiscoveryConfig, id types.ID, config string) (cs string, rerr error)`: the v3
discovery protocol, over a `clientv3.Client` to the discovery service it dials (`newDiscovery`): it reads the
cluster size, registers this member's `config` under the token's prefix, waits until the cluster is full and
returns the members' `--initial-cluster` string. `bootstrapNewClusterNoWAL` (`bootstrap.go:389`) calls it when
`cfg.ShouldDiscover()`. Not translated: its body is a network client of the etcd discovery service (gRPC through
`clientv3`, whose dial path nothing here translates with bodies), with retries over timers.

**An `opaque` body, not a model.** Nothing here says what it does. It is an uninterpreted constant of the language,
the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated
`Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another
body (pin gate, etcd-grove#94). Nothing is claimed about it: a proof that reaches the discovery branch of
`bootstrapNewClusterNoWAL` would state what it relies on as its own trust-boundary assumption. Until 2026-12-16
names-only (the entry free). -/
opaque JoinCluster.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.v3discovery

end Perennial
