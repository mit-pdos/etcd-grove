/-
Trusted code for `k8s.io/apimachinery/pkg/util/runtime`, in namespace `k8s_io.apimachinery.pkg.util.runtime` like the generated package
(`Code/k8s_io/apimachinery/pkg/util/runtime.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.util.runtime

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apimachinery/pkg/util/runtime/ImplOk.lean`). -/

/-- `runtime.go:90` (apimachinery `0b7d352f711c`) `func HandleCrashWithLogger(logger klog.Logger, additionalHandlers ...func(context.Context, interface{}))`: `recover()`; with a panic in flight, the handlers and (`ReallyCrash`) a re-panic. Claim: `HandleCrashWithLogger.implOk`. -/
opaque HandleCrashWithLogger.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.util.runtime

end Perennial
