/-
Trusted code for `google.golang.org/grpc/internal/backoff` (the grpc model's, `models/grpc/internal/backoff`,
grpc-go v1.84.0's file unchanged), in namespace `google_golang_org.grpc.internal.backoff` like the generated
package (`Code/google_golang_org/grpc/internal/backoff.toml`): `Exponential.Backoff`, as an `opaque` body
(etcd-grove#94 pinC, 2026-12-16: the translate-closure rule).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.grpc.internal.backoff

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `backoff.go:56` `func (bc Exponential) Backoff(retries int) time.Duration`: `BaseDelay` at 0 retries,
else `BaseDelay` multiplied by `Multiplier` per retry up to `MaxDelay`, randomized by
`1 + Jitter*(rand.Float64()*2-1)` (`backoff.go:70`), 0 if negative. Not translated: `rand.Float64` is
`math/rand/v2`'s (the runtime's random source), which neither Perennial nor this repository translates.

**An `opaque` body, not a model.** Nothing is claimed about it: an uninterpreted constant of the language,
the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no `GoSemanticsFunctions`), to
which goose's `Assumptions` pin the method table entries of `Exponential` and `*Exponential`, so that the
grpc model's translated `ClientConn.getTransportConn` (`models/grpc/model_clientconn.go:399`,
`DefaultExponential.Backoff(retries)`) calls a fixed body. No axiom is about it. -/
opaque Exponential.Backoff.impl [GooseExts] [GoGlobalContext] : val

end code
end
