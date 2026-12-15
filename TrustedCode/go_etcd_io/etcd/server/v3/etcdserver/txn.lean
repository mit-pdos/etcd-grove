/-
Trusted code for `go.etcd.io/etcd/server/v3/etcdserver/txn`, in namespace `go_etcd_io.etcd.server.v3.etcdserver.txn` like the generated package
(`Code/go_etcd_io/etcd/server/v3/etcdserver/txn.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.etcdserver.txn

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_etcd_io/etcd/server/v3/etcdserver/txn.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `server/etcdserver/txn/util.go:29` (the fork's pin) `func WarnOfExpensiveRequest(lg, warningApplyDuration, now, reqStringer, respMsg, err)`: returns at once if `time.Since(now) <= warningApplyDuration`; else `isNil(respMsg)`, `proto.Size(respMsg)` if not nil, and `warnOfExpensiveGenericRequest` (`lg.Warn` with `reqStringer.String()`).

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `txn.WarnOfExpensiveRequest.implOk`, which has a model witness `txn.WarnOfExpensiveRequest.implOk_witness` (in the axiom's file). -/
opaque WarnOfExpensiveRequest.impl [GooseExts] [GoGlobalContext] : val

/-- `server/etcdserver/txn/util.go:40` (the fork's pin) `func WarnOfFailedRequest(lg, now, reqStringer, respMsg, err)`: `isNil(respMsg)`, `proto.Size(respMsg)` if not nil, then `lg.Warn("failed to apply request", ...)` with `reqStringer.String()`.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `txn.WarnOfFailedRequest.implOk`, which has a model witness `txn.WarnOfFailedRequest.implOk_witness` (in the axiom's file). -/
opaque WarnOfFailedRequest.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.server.v3.etcdserver.txn

end Perennial
