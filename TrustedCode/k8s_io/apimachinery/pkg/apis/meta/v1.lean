/-
Trusted code for `k8s.io/apimachinery/pkg/apis/meta/v1`, in namespace
`k8s_io.apimachinery.pkg.apis.«meta».v1` like the generated package
(`Code/k8s_io/apimachinery/pkg/apis/meta/v1.toml`): its first `init` function, as an `opaque` body.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.apis.«meta».v1

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `register.go`'s `init` (`init.1`, `zz_generated.conversion.go`'s, is translated):

```go
func init() {
	scheme.AddUnversionedTypes(SchemeGroupVersion, optionsTypes...)

	utilruntime.Must(AddMetaToScheme(scheme))

	// register manually. This usually goes through the SchemeBuilder, which we cannot use here.
	utilruntime.Must(RegisterDefaults(scheme))
}
```

Not translated (`runtime.Scheme`'s registrations go through `reflect`; `scheme` is skipped).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/k8s_io/apimachinery/pkg/apis/meta/v1/Init.lean`): it returns. That axiom has a
model: read this constant as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file).
Until 2026-12-15 the init was names-only and the axiom `initFuncsOk` was about `@! init.«0»`, the table
entry of whatever instance, which an instance binding it to a non-returning body refuted
(etcd-grove#94). -/
opaque init.«0».impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.apis.«meta».v1

end Perennial
