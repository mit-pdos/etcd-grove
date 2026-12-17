/-
Trusted code for `k8s.io/apimachinery/pkg/labels`, in namespace `k8s_io.apimachinery.pkg.labels` like the
generated package (`Code/k8s_io/apimachinery/pkg/labels.toml`): `internalSelector.Matches`, as an `opaque`
body (etcd-grove#94 dyn, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.apimachinery.pkg.labels

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `internalSelector.Matches` (`selector.go:422-429`, apimachinery `ef23adaea1b3` of the fork):

```go
func (s internalSelector) Matches(l Labels) bool {
	for ix := range s {
		if matches := s[ix].Matches(l); !matches {
			return false
		}
	}
	return true
}
```

Not translated (`Requirement.Matches` calls `strconv.ParseInt` and klog, which labels does not import).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance. Goose's `Assumptions` pin the method table to it
(`internalSelector.TypeAssumptions.Matches_unfold`), and the one claim made about it is `selOk`'s
(`Proof/k8s_io/apimachinery/pkg/apis/meta/v1/SelDefs.lean`), which `metav1.LabelSelectorAsSelector`'s
trust-boundary axiom gives of the selector it builds. -/
opaque internalSelector.Matches.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.apimachinery.pkg.labels

end Perennial
