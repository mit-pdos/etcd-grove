/-
Trusted code for `k8s.io/api/core/v1`, in namespace `k8s_io.api.core.v1` like the generated package
(`Code/k8s_io/api/core/v1.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.api.core.v1

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/api/core/v1/ImplOk.lean`). -/

/-- `register.go:32` (api `067c983ccbc3`) `func Resource(resource string) schema.GroupResource`: `SchemeGroupVersion.WithResource(resource).GroupResource()`, a struct value. Claim: `Resource.implOk`. -/
opaque Resource.impl [GooseExts] [GoGlobalContext] : val

/-- `zz_generated.deepcopy.go:2789` (api `067c983ccbc3`) `func (in *Node) DeepCopyObject() runtime.Object`: `in.DeepCopy()` (a fresh deep copy), as a `runtime.Object`. Claim: `Node.DeepCopyObject.implOk`. -/
opaque Node.DeepCopyObject.impl [GooseExts] [GoGlobalContext] : val

/-- `zz_generated.deepcopy.go:3965` (api `067c983ccbc3`) `func (in *Pod) DeepCopyObject() runtime.Object`: `in.DeepCopy()` (a fresh deep copy), as a `runtime.Object`. Claim: `Pod.DeepCopyObject.implOk`. -/
opaque Pod.DeepCopyObject.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.api.core.v1

end Perennial
