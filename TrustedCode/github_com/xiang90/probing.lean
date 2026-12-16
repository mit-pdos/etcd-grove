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

/-- `prober.go:31` (probing `a49e3df8f510`) `func NewProber(tr http.RoundTripper) Prober`: `p := &prober{targets:
make(map[string]*status)}`, `p.tr` set to `tr` (or `http.DefaultTransport` for a nil `tr`), `return p`.

**An `opaque` body, not a model.** The claim made about it is the trust-boundary axiom `probing.NewProber.implOk`. -/
opaque NewProber.impl [GooseExts] [GoGlobalContext] : val

/-- `server.go:9` (probing `a49e3df8f510`) `func NewHandler() http.Handler`: `return &httpHealth{}`.

**An `opaque` body, not a model.** The claim made about it is the trust-boundary axiom `probing.NewHandler.implOk`. -/
opaque NewHandler.impl [GooseExts] [GoGlobalContext] : val

/-- `prober.go:110` `func (p *prober) Remove(id string) error`: under `p.mu`, `ErrNotFound` for an unknown `id`, else
closes the target's `stopC`, deletes it and returns nil.

**An `opaque` body, not a model.** Pinned so that `methods (ptr prober) "Remove"` is this body in every instance; the
claim made about it (it returns) is part of `probing.NewProber.implOk`'s post (`probing.proberOk`). -/
opaque prober.Remove.impl [GooseExts] [GoGlobalContext] : val

/-- `prober.go:123` `func (p *prober) RemoveAll()`: under `p.mu`, closes every target's `stopC` and replaces the map
by an empty one.

**An `opaque` body, not a model.** Pinned so that `methods (ptr prober) "RemoveAll"` is this body in every instance;
the claim made about it (it returns) is part of `probing.NewProber.implOk`'s post (`probing.proberOk`). -/
opaque prober.RemoveAll.impl [GooseExts] [GoGlobalContext] : val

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
