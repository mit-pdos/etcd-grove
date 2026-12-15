/-
Trusted code for `k8s.io/utils/trace`, in namespace `k8s_io.utils.trace` like the generated package (`Code/k8s_io/utils/trace.toml`):
the names-only functions and methods its axioms speak of, `opaque` (etcd-grove#94 N9a).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.utils.trace

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-! ### The names-only functions and methods the axioms speak of (etcd-grove#94 N9a, 2026-12-15)

Each is goose `trusted`: an `opaque` body, the same in every semantics instance, to which the package's
`Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). **Not models**: an `opaque` body, not a
model; the claim made about each is its trust-boundary axiom `X.implOk` (`Proof/k8s_io/utils/trace/ImplOk.lean`). -/

/-- k8s.io/utils `be93311217bd` `trace/trace.go:207-212` `func (t *Trace) LogIfLong(threshold time.Duration)`: under `t.lock`, `t.threshold = &threshold`; then `t.Log()`. Claim: `Trace.LogIfLong.implOk`. -/
opaque Trace.LogIfLong.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.utils.trace

end Perennial
