/-
Trusted code for `k8s.io/apimachinery/pkg/api/meta`, in namespace `k8s_io.apimachinery.pkg.api.«meta»` like the generated package
(`Code/k8s_io/apimachinery/pkg/api/meta.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.api.«meta»

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apimachinery/pkg/api/meta/ImplOk.lean`). -/

/-- `help.go:80` (apimachinery `0b7d352f711c`) `func GetItemsPtr(list runtime.Object) (interface{}, error)`: by reflection (`conversion.EnforcePtr`, `FieldByName("Items")`), a pointer to the list's `Items` field. Claim: `GetItemsPtr.implOk`. -/
opaque GetItemsPtr.impl [GooseExts] [GoGlobalContext] : val

/-- `help.go:294` (apimachinery `0b7d352f711c`) `func SetList(list runtime.Object, objects []runtime.Object) error`: by reflection, `Items` set to a fresh slice holding the objects (each assigned or converted). Claim: `SetList.implOk`. -/
opaque SetList.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.api.«meta»

end Perennial
