/-
Trusted code for `go.etcd.io/etcd/client/pkg/v3/transport`, in namespace `go_etcd_io.etcd.client.pkg.v3.transport` like the generated package
(`Code/go_etcd_io/etcd/client/pkg/v3/transport.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 batch S).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.client.pkg.v3.transport

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 batch S, 2026-12-16) goose `trusted` (`Code/go_etcd_io/etcd/client/pkg/v3/transport.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `timeout_transport.go:27` (etcd fork) `func NewTimeoutTransport(info TLSInfo, dialtimeoutd, rdtimeoutd,
wtimeoutd time.Duration) (*http.Transport, error)`: `NewTransport(info, dialtimeoutd)` (an `*http.Transport`, or the
error of reading `info`'s certificates), `MaxIdleConnsPerHost` set and its `Dial` a `rwTimeoutDialer`.

**An `opaque` body, not a model.** The claim made about it is the trust-boundary axiom
`transport.NewTimeoutTransport.implOk`. -/
opaque NewTimeoutTransport.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.client.pkg.v3.transport

end Perennial
