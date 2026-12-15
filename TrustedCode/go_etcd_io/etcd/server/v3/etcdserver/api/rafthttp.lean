/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp`, in namespace
`go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp.toml`): the names-only function the proofs
name, as an `opaque` body (etcd-grove#94 N batch, 2026-12-15).

It is goose `trusted`: an `opaque` body, the same in every semantics instance (it takes no
`GoLocalContext` and no `GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry
(`FuncUnfold`). **Not a model**: nothing here says what it does. The claim made about it is its
trust-boundary axiom `rafthttp.addPeerToProber.implOk`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/ImplOk.lean`). Go source: the etcd fork at
`8b012706e4ed`.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `probing_status.go:41-58` `func addPeerToProber(lg *zap.Logger, p probing.Prober, id string, us
[]string, roundTripperName string, rttSecProm *prometheus.HistogramVec)`: builds `hus[i] = us[i] +
ProbingPrefix`, calls `p.AddHTTP(id, proberInterval, hus)`, then `p.Status(id)` (on an error a warning
and return) and starts `go monitorProbingStatus(lg, s, id, roundTripperName, rttSecProm)` (`:60-98`: a
loop that logs the status's health and clock drift and observes its round trip in
`rttSecProm.WithLabelValues(id)`, until the status's `StopNotify`). An `opaque` body, not a model; the
claim made about it is the trust-boundary axiom `rafthttp.addPeerToProber.implOk`. -/
opaque addPeerToProber.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp

end Perennial
