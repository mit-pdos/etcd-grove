/-
Trusted code for go-cmp's `cmp`, in namespace `github_com.google.go_cmp.cmp` like the generated
package (`Code/github_com/google/go_cmp/cmp.toml`, project k8s-apiserver): `Diff`, which the k8s
checker's trust-boundary axiom speaks of, as an `opaque` body (etcd-grove#94 N10, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.google.go_cmp.cmp

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `compare.go:115` (go-cmp v0.7.0) `func Diff(x, y interface{}, opts ...Option) string`: compares
`x` and `y` by reflection (`Equal`'s rules under `opts`) and returns a report of the differences,
`""` when equal. Goose `trusted`: an `opaque` body, the same in every semantics instance. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim made about it is its trust-boundary axiom
`cmp.Diff.implOk_eventRefs` (`Proof/github_com/google/go_cmp/cmp/Diff.lean`). -/
opaque Diff.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.google.go_cmp.cmp

end Perennial
