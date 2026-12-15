/-
Trusted code for `go.etcd.io/etcd/pkg/v3/netutil`, in namespace `go_etcd_io.etcd.pkg.v3.netutil` like the generated package
(`Code/go_etcd_io/etcd/pkg/v3/netutil.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.pkg.v3.netutil

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_etcd_io/etcd/pkg/v3/netutil.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `pkg/netutil/host_normalize.go:31` (the fork's pin) `func normalizeHost(host string) string`: `net.SplitHostPort`, `net.ParseIP` of the host, then `ip.String()` and the normalized port (brackets for IPv6), or `host` itself.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `netutil.normalizeHost.implOk`, which has a model witness `netutil.normalizeHost.implOk_witness` (in the axiom's file). -/
opaque normalizeHost.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.pkg.v3.netutil

end Perennial
