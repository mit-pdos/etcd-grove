/-
Trusted code for `go.etcd.io/etcd/pkg/v3/httputil`, in namespace `go_etcd_io.etcd.pkg.v3.httputil` like the generated package
(`Code/go_etcd_io/etcd/pkg/v3/httputil.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 N8).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.pkg.v3.httputil

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/go_etcd_io/etcd/pkg/v3/httputil.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `pkg/httputil/httputil.go:32` (the fork's pin) `func GracefulClose(resp *http.Response)`: `io.Copy(io.Discard, resp.Body)`, then `resp.Body.Close()`.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `httputil.GracefulClose.implOk`, which has a model witness `httputil.GracefulClose.implOk_witness` (in the axiom's file). -/
opaque GracefulClose.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.pkg.v3.httputil

end Perennial
