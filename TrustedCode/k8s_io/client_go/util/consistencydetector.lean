/-
Trusted code for `k8s.io/client-go/util/consistencydetector`, in namespace `k8s_io.client_go.util.consistencydetector` like the generated package
(`Code/k8s_io/client_go/util/consistencydetector.toml`): its `init` function, as an `opaque` body.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.client_go.util.consistencydetector

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `data_consistency_detector.go`'s `init` (client-go `569675c57fa3`; the package's only one):

```go
func init() {
	dataConsistencyDetectionForWatchListEnabled, _ = strconv.ParseBool(os.Getenv("KUBE_WATCHLIST_INCONSISTENCY_DETECTOR"))
}
```

Not translated (the package is names-only, and the variable it writes is goose-skipped: no Lean name,
so no verified code reads it).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/k8s_io/client_go/util/consistencydetector/Init.lean`): it returns. That axiom has a
model: read this constant as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file).
Until 2026-12-15 the init was names-only and the axiom `initFuncsOk` was about `@! init.«0»`, the table
entry of whatever instance, which an instance binding it to a non-returning body refuted
(etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.client_go.util.consistencydetector

end Perennial
