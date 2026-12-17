/-
Trusted code for `k8s.io/apiserver/pkg/features`, in namespace `k8s_io.apiserver.pkg.features` like the
generated package (`Code/k8s_io/apiserver/pkg/features.toml`): its `init` function, as an `opaque` body
(etcd-grove#94 dyn, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apiserver.pkg.features

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `kube_features.go`'s `init` (`kube_features.go:347-350`, apiserver `ef23adaea1b3` of the fork; the
package's only one):

```go
func init() {
	runtime.Must(utilfeature.DefaultMutableFeatureGate.AddVersioned(defaultVersionedKubernetesFeatureGates))
	runtime.Must(zpagesfeatures.AddFeatureGates(utilfeature.DefaultMutableFeatureGate))
}
```

Not translated (it reads the skipped `defaultVersionedKubernetesFeatureGates` and calls featuregate's
names-only `AddVersioned`).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance. Goose's `Assumptions` pin the function table to
it (`init.«0»_unfold : FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the
trust-boundary axiom `init_0_implOk` (`Proof/k8s_io/apiserver/pkg/features/Init.lean`): given the
`*featureGate` `DefaultMutableFeatureGate` holds, it returns, and that gate then meets `featureGateOk`.
Until 2026-12-15 the init was names-only and the axiom `init_0_ok` was about `@! init.«0»` and any gate. -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apiserver.pkg.features

end Perennial
