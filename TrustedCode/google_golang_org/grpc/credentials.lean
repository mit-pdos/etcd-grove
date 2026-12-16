/-
Trusted code for `google.golang.org/grpc/credentials` (the grpc model's, `models/grpc/credentials`), in
namespace `google_golang_org.grpc.credentials` like the generated package
(`Code/google_golang_org/grpc/credentials.toml`): `NewTLS`, as an `opaque` body (etcd-grove#94 pinC,
2026-12-16: the translate-closure rule).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace google_golang_org.grpc.credentials

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `tls.go:222` `func NewTLS(c *tls.Config) TransportCredentials`: `applyDefaults(c)` (`credinternal.CloneTLSConfig`, a
`tls.Config.Clone()`, with grpc's ALPN, cipher-suite and minimum-version defaults), wrapping a non-nil
`GetConfigForClient` so that its result gets the same defaults, and returns `&tlsCreds{config}`. Not
translated: `crypto/tls` (`Config.Clone`, its fields) is names only in this repository.

**An `opaque` body, not a model.** Nothing is claimed about it: an uninterpreted constant of the language,
the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no `GoSemanticsFunctions`), to
which goose's `Assumptions` pin the function table entry (`NewTLS_unfold`), so that etcd's translated
`credentials.NewTransportCredential` (`client/v3/credentials/credentials.go:29`) calls a fixed body. No
axiom is about it. -/
opaque NewTLS.impl [GooseExts] [GoGlobalContext] : val

end code
end
