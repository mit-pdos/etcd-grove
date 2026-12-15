/-
Trusted code for `k8s.io/client-go/features`, in namespace `k8s_io.client_go.features` like the generated package
(`Code/k8s_io/client_go/features.toml`): its `init` function, as an `opaque` body.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.client_go.features

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `features.go`'s `init` (client-go `569675c57fa3`; the package's only one):

```go
func init() {
	envVarGates := newEnvVarFeatureGates(unversionedFeatureGates(defaultVersionedKubernetesFeatureGates))

	wrappedFeatureGates := &featureGatesWrapper{envVarGates}
	featureGates.Store(wrappedFeatureGates)
}
```

Not translated (it reads the names-only `defaultVersionedKubernetesFeatureGates` and `internalPackages`,
through `naming.GetNameFromCallsite`, and stores into the `atomic.Value` of the names-only `featureGates`,
which the proofs know nothing of: `features.gateIs` is a premise, `Proof/k8s_io/client_go/features/GateDefs.lean`).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/k8s_io/client_go/features/Init.lean`): it returns. That axiom has a
model: read this constant as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file).
Until 2026-12-15 the init was names-only and the axiom `initFuncsOk` was about `@! init.«0»`, the table
entry of whatever instance, which an instance binding it to a non-returning body refuted
(etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.client_go.features

end Perennial
