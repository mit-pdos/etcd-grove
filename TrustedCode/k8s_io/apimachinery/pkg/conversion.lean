/-
Trusted code for `k8s.io/apimachinery/pkg/conversion`, in namespace `k8s_io.apimachinery.pkg.conversion` like the generated package
(`Code/k8s_io/apimachinery/pkg/conversion.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.conversion

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apimachinery/pkg/conversion/ImplOk.lean`). -/

/-- `helper.go:27` (apimachinery `0b7d352f711c`) `func EnforcePtr(obj interface{}) (reflect.Value, error)`: `reflect.ValueOf(obj)`, an error unless of kind `Pointer` and not nil, else `v.Elem()`. Claim: `EnforcePtr.implOk`. -/
opaque EnforcePtr.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.conversion

end Perennial
