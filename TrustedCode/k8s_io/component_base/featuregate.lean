/-
Trusted code for `k8s.io/component-base/featuregate`, in namespace `k8s_io.component_base.featuregate` like
the generated package (`Code/k8s_io/component_base/featuregate.toml`): the two methods of `*featureGate`
the default gate's specs name, `Enabled` and `Set`, as `opaque` bodies (etcd-grove#94 dyn, 2026-12-15).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace k8s_io.component_base.featuregate

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `(*featureGate).Enabled` (`feature_gate.go:947-952`, component-base `cd2c1afd246a`):

```go
func (f *featureGate) Enabled(key Feature) bool {
	v := featureEnabled(key, f.enabled.Load().(map[Feature]bool), f.known.Load().(map[Feature]VersionedSpecs), f.EmulationVersion(), f.MinCompatibilityVersion())
	f.unsafeRecordQueried(key)
	return v
}
```

Not translated (the package is names-only: the versioned specs' closure, `featureEnabled`,
`featureSpecAtEmulationAndMinCompatVersion`, apimachinery's `version`, and the gate's atomics).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance. Goose's `Assumptions` pin the method table to it
(`featureGate.TypeAssumptions.ptr_Enabled_unfold`), and the one claim made about it is the default gate's
`featureGateOk` (`Proof/k8s_io/apiserver/pkg/util/feature/Gate.lean`), which the trust-boundary axiom
`k8s_io.apiserver.pkg.features.init_0_implOk` (`Proof/k8s_io/apiserver/pkg/features/Init.lean`) gives
of the `*featureGate` `DefaultMutableFeatureGate` holds. -/
opaque featureGate.Enabled.impl [GooseExts] [GoGlobalContext] : val

/-- `(*featureGate).Set` (`feature_gate.go:361-363`, component-base `cd2c1afd246a`):

```go
func (f *featureGate) Set(value string) error {
	return f.SetWithLogger(klog.Background(), value)
}
```

Not translated (`SetWithLogger`'s parse, `SetFromMapWithLogger`'s checks under the gate's lock, klog).

**An `opaque` body, not a model**, as `featureGate.Enabled.impl`: the method table is pinned to it
(`featureGate.TypeAssumptions.ptr_Set_unfold`), and the one claim made about it is `featureGateOk`'s,
given by the axiom `k8s_io.apiserver.pkg.features.init_0_implOk`. -/
opaque featureGate.Set.impl [GooseExts] [GoGlobalContext] : val

end code
end

end k8s_io.component_base.featuregate

end Perennial
