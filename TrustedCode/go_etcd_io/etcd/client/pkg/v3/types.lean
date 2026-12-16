/-
Trusted code for `go.etcd.io/etcd/client/pkg/v3/types`, in namespace `go_etcd_io.etcd.client.pkg.v3.types` like the
generated package (`Code/go_etcd_io/etcd/client/pkg/v3/types.toml`): the functions goose `trusted` lists, each an
`opaque` body (etcd-grove#94 batch S).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.client.pkg.v3.types

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 batch S, 2026-12-16, coordinator-E 7742572960) goose `trusted`
(`Code/go_etcd_io/etcd/client/pkg/v3/types.toml`): not translated. Each is an `opaque` body, the same in every
`go.Semantics` instance (it takes no `GoLocalContext` and no `GoSemanticsFunctions`), to which the package's
`Assumptions` pin the table entry (`FuncUnfold`). -/

/-- `client/pkg/types/urls.go:28` (the fork's pin) `func NewURLs(strs []string) (URLs, error)`: `make([]url.URL,
len(strs))` (an error if empty); for each string `strings.TrimSpace`, `url.Parse`, for an `http`/`https` URL the
`net.SplitHostPort(u.Host)` and empty-path checks (`fmt.Errorf` errors), `unix`/`unixs` accepted, any other scheme an
error; `all[i] = *u`; then `URLs.Sort` and the slice.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the trust-boundary
axiom `types.NewURLs.implOk`, which has a witness `types.NewURLs.implOk_witness` (in the axiom's file). -/
opaque NewURLs.impl [GooseExts] [GoGlobalContext] : val

end code
end

end go_etcd_io.etcd.client.pkg.v3.types

end Perennial
