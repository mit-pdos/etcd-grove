/-
Trusted code for `k8s.io/apimachinery/pkg/util/validation`, in namespace `k8s_io.apimachinery.pkg.util.validation` like the generated package
(`Code/k8s_io/apimachinery/pkg/util/validation.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.util.validation

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apimachinery/pkg/util/validation/ImplOk.lean`). -/

/-- `validation.go:201` (apimachinery `0b7d352f711c`) `func IsDNS1123Subdomain(value string) []string`: the length check and `dns1123SubdomainRegexp.MatchString`, the messages of the failed ones. Claim: `IsDNS1123Subdomain.implOk`. -/
opaque IsDNS1123Subdomain.impl [GooseExts] [GoGlobalContext] : val

/-- `validation.go:125` (apimachinery `0b7d352f711c`) `func IsDomainPrefixedKey(fldPath *field.Path, key string) field.ErrorList`: `field.Required`/`field.Invalid` errors for an empty key, a bad label key or a bad domain prefix. Claim: `IsDomainPrefixedKey.implOk`. -/
opaque IsDomainPrefixedKey.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.util.validation

end Perennial
