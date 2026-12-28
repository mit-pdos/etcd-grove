/-
Trusted code for `go.etcd.io/etcd/server/v3/auth`, in namespace `go_etcd_io.etcd.server.v3.auth` like
the generated package (`Code/go_etcd_io/etcd/server/v3/auth.toml`): the names-only functions and
methods etcd's axioms speak of (etcd-grove#94 N7, 2026-12-15).

Each is goose `trusted`: an `opaque` body, the same in every semantics instance (it takes no
`GoLocalContext` and no `GoSemanticsFunctions`), to which the package's `Assumptions` pin the table
entry (`FuncUnfold`, `MethodUnfold (ptr authStore)`). **Not models**: nothing here says what a body
does; the one claim made about each is its trust-boundary axiom `X.implOk`
(`Proof/go_etcd_io/etcd/server/v3/auth/ImplOk.lean`), whose model is `X.implOk_witness`
(`ImplOkWitness.lean`, same directory). Until 2026-12-28 `redactToken` (translated with its body
since) and `newTokenProviderJWT` (outside `NewTokenProvider`'s spec since) were here too.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.auth

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `store.go:1031-1076` (etcd fork `8b012706e4ed`) `func (as *authStore) AuthInfoFromTLS(ctx
context.Context) (ai *AuthInfo)`: `peer.FromContext(ctx)`; no peer, or a nil `AuthInfo`, gives `nil`;
the checked assertion `peer.AuthInfo.(credentials.TLSInfo)` (the fork's, D19l) failing gives `nil`;
otherwise, for the first verified chain with a certificate, a fresh `AuthInfo` of its common name and
`as.Revision()`, dropped (`nil`) when the incoming metadata is missing or carries
`grpcgateway-accept` (logged); `ai` returned. Not translated (`credentials.TLSInfo` and the x509
chains are axiomatized types). **An `opaque` body, not a model**: the claim made about it is the
trust-boundary axiom `authStore.AuthInfoFromTLS.implOk`. -/
opaque authStore.AuthInfoFromTLS.impl [GooseExts] [GoGlobalContext] : val

/-- Pinned by `tokenSimple.TypeAssumptions.ptr_genTokenPrefix_unfold`.
The model for the single assumption about this body is
`Perennial.EtcdGrove.auth.prefix.implOk_witness`. -/
opaque tokenSimple.genTokenPrefix.impl : val

end code
end

end go_etcd_io.etcd.server.v3.auth

end Perennial
