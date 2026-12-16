/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/membership`, in namespace `go_etcd_io.etcd.server.v3.etcdserver.api.membership` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.membership

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `server/etcdserver/api/membership/cluster.go:213` (the fork's pin) `func (c *RaftCluster) String() string`: under `c.Lock()`, the cluster id, the members (`fmt.Sprintf("%+v", m)`, reflection-driven formatting of `*Member`) and the removed ids into a `strings.Builder`.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `membership.RaftCluster.String.implOk`, which has a model witness `membership.RaftCluster.String.implOk_witness` (in the axiom's file). -/
opaque RaftCluster.String.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.membership

end Perennial
