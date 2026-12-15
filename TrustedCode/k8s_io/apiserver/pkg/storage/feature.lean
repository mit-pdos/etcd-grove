/-
Trusted code for `k8s.io/apiserver/pkg/storage/feature`, in namespace `k8s_io.apiserver.pkg.storage.feature` like the generated package
(`Code/k8s_io/apiserver/pkg/storage/feature.toml`): the names-only functions and methods its proofs' axioms speak of, as
`opaque` bodies (etcd-grove#94 N9b).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apiserver.pkg.storage.feature

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the proofs' axioms speak of (etcd-grove#94 N9b, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: the claim made about
each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/apiserver/pkg/storage/feature/ImplOk.lean`). -/

/-- `feature_support_checker.go:113` (apiserver `9c4ec15b8038`) `func (f *defaultFeatureSupportChecker) CheckClient(ctx context.Context, c client, feature storage.Feature)`: for `RequestWatchProgress`, `f.checkClient(ctx, c)` (under `f.lock`, a goroutine per endpoint not yet checked, polling its `Status`); otherwise `runtime.HandleError`. Claim: `defaultFeatureSupportChecker.CheckClient.implOk`. -/
opaque defaultFeatureSupportChecker.CheckClient.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apiserver.pkg.storage.feature

end Perennial
