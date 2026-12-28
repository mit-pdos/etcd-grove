/-
Trusted code for `go.etcd.io/etcd/server/v3/auth`, in namespace `go_etcd_io.etcd.server.v3.auth` like
the generated package (`Code/go_etcd_io/etcd/server/v3/auth.toml`): `tokenSimple.genTokenPrefix`, the one body
an axiom of ours speaks of (`Proof/go_etcd_io/etcd/server/v3/auth/PrefixTrust.lean`). Until 2026-12-28
`redactToken` and `AuthInfoFromTLS` (translated with their bodies since) and `newTokenProviderJWT` (outside
`NewTokenProvider`'s spec since) were here too.

It is goose `trusted`: an `opaque` body, the same in every semantics instance (it takes no `GoLocalContext`
and no `GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry
(`MethodUnfold (ptr tokenSimple)`). **Not a model**: nothing here says what the body does.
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

/-- Pinned by `tokenSimple.TypeAssumptions.ptr_genTokenPrefix_unfold`.
The model for the single assumption about this body is
`Perennial.EtcdGrove.auth.prefix.implOk_witness`. -/
opaque tokenSimple.genTokenPrefix.impl : val

end code
end

end go_etcd_io.etcd.server.v3.auth

end Perennial
