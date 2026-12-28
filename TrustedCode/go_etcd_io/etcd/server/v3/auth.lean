/-
Trusted code for `go.etcd.io/etcd/server/v3/auth`, in namespace `go_etcd_io.etcd.server.v3.auth` like
the generated package (`Code/go_etcd_io/etcd/server/v3/auth.toml`): the names-only functions and
methods etcd's axioms speak of (etcd-grove#94 N7, 2026-12-15). `redactToken` and `AuthInfoFromTLS` were here until
2026-12-28: translated with their bodies since.

Each is goose `trusted`: an `opaque` body, the same in every semantics instance (it takes no
`GoLocalContext` and no `GoSemanticsFunctions`), to which the package's `Assumptions` pin the table
entry (`FuncUnfold`, `MethodUnfold (ptr tokenSimple)`). **Not models**: nothing here says what a body
does; the one claim made about each is its trust-boundary axiom `X.implOk`
(`Proof/go_etcd_io/etcd/server/v3/auth/ImplOk.lean`), whose model is `X.implOk_witness`
(`ImplOkWitness.lean`, same directory).
-/
module

public import Perennial.Golang.Defn
-- `AuthInfoFromTLS`'s translated body names these packages' types (`x509.Certificate`,
-- `pkix.Name`), which `auth` does not import in Go (it reaches them through `tls.ConnectionState`'s fields),
-- so goose emits no import of them; nothing here models them.
public import Code.crypto.x509
public import Code.crypto.x509.pkix

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace go_etcd_io.etcd.server.v3.auth

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `jwt.go:127-177` (etcd fork `8b012706e4ed`) `func newTokenProviderJWT(lg *zap.Logger, optMap
map[string]string) (*tokenJWT, error)`: a nil `lg` replaced by `zap.NewNop()`; the options parsed
(`jwtOptions.ParseWithDefaults`: `strconv`, the signing method's lookup, `os.ReadFile` of the key
files), an error returned as `ErrInvalidAuthOpts` after logging; the unknown option names warned
about; the key loaded (`opts.Key()`: golang-jwt's PEM parsers), its error returned; then a fresh
`*tokenJWT`, `verifyOnly` set when the key is a public key of the signing method's kind. Not
translated (`crypto`, `golang-jwt`). **An `opaque` body, not a model**: the claim made about it is
the trust-boundary axiom `newTokenProviderJWT.implOk`. -/
opaque newTokenProviderJWT.impl [GooseExts] [GoGlobalContext] : val

/-- Pinned by `tokenSimple.TypeAssumptions.ptr_genTokenPrefix_unfold`.
The model for the single assumption about this body is
`Perennial.EtcdGrove.auth.prefix.implOk_witness`. -/
opaque tokenSimple.genTokenPrefix.impl : val

end code
end

end go_etcd_io.etcd.server.v3.auth

end Perennial
