/-
Trusted code for `github.com/xiang90/probing`, in namespace `github_com.xiang90.probing` like the generated package
(`Code/github_com/xiang90/probing.toml`): the functions goose `trusted` lists, each an `opaque` body (etcd-grove#94 batch S).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.xiang90.probing

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! (etcd-grove#94 batch S, 2026-12-16) goose `trusted` (`Code/github_com/xiang90/probing.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `server.go:9` (probing `a49e3df8f510`) `func NewHandler() http.Handler`: `return &httpHealth{}`.

**An `opaque` body, not a model.** The claim made about it is the trust-boundary axiom `probing.NewHandler.implOk`. -/
opaque NewHandler.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:21` `func (h *httpHealth) ServeHTTP(w http.ResponseWriter, r *http.Request)`: `json.NewEncoder(w).Encode(
Health{OK: true, Now: time.Now()})`, its error ignored.

**An `opaque` body, not a model.** Pinned so that `methods (ptr httpHealth) "ServeHTTP"` is this body in every instance;
the claim made about it (a handler of the probing path, `http.handlerFor`) is part of `probing.NewHandler.implOk`'s
post. -/
opaque httpHealth.ServeHTTP.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.xiang90.probing

end Perennial
