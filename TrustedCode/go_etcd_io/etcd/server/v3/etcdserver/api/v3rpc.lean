/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc`, in namespace `go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `server/etcdserver/api/v3rpc/interceptor.go:91` (the fork's pin) `func logUnaryRequestStats(ctx, lg, warnLatency, info, startTime, req, resp)`: the call's duration; if the logger is at debug level or the call was slow, the peer (`peer.FromContext`), the request's and response's sizes and stringers by message type, and `lg.Debug`/`lg.Warn`.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `v3rpc.logUnaryRequestStats.implOk`, which has a model witness `v3rpc.logUnaryRequestStats.implOk_witness` (in the axiom's file). -/
opaque logUnaryRequestStats.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc

end Perennial
