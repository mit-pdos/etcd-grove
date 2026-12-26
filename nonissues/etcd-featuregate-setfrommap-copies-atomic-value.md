---
upstream: none
checked: 2026-12-24
links: []
blocks-proof: no
---

# pkg/featuregate: `SetFromMap` logs its `atomic.Value` by value, which `sync/atomic` says must not be copied

The last step of `(*featureGate).SetFromMap` is `f.lg.Info(fmt.Sprintf("feature gates: %v", f.enabled))`
(`pkg/featuregate/feature_gate.go:246`, at the pinned fork commit `4fdcfabf5d6e` and at etcd-io/etcd@f85a0b355).
`f.enabled` is an `atomic.Value`, so the call copies it, two lines after `f.enabled.Store(enabled)`. The type's
documentation: "Once `Value.Store` has been called, a Value must not be copied" and "A Value must not be copied
after first use" (`sync/atomic/value.go`, go1.27.3).

**Why not an issue:** a documentation contract only, found by code reading; no race and no wrong output found. The copy
is a plain read of the two words, made with `f.lock` held. Every `Store` to `enabled` or `known` of a gate already in
use holds `f.lock` too (`SetFromMap`, `Add`, `OverrideDefault`); the others, in `New` and `DeepCopy`, are to a gate not
yet returned. The methods that take no lock (`Enabled`, `GetAll`, `String`, `KnownFeatures`, `DeepCopy`) only `Load`.

`go vet` does not report it: `go vet ./featuregate/` and `go vet -copylocks ./featuregate/` with go1.27.3, in `pkg/v3`
at the pinned commit, print nothing and exit 0. The `copylocks` check finds types with a `Lock` method or a `noCopy`
field, and `atomic.Value` has neither: in a control file it reports the same call on an `atomic.Int64` and on a
`sync.Mutex`, and not on an `atomic.Value`.

## Proof

no, in the sense of `issues/README.md` (it makes no top-level property false). But this line is what keeps the success
of `SetFromMap`, and so of `Set` (`--feature-gates`), unproved: Perennial's model of `fmt` is stuck on `%v` of a struct
holding a map. `SetFromMap.wp_proof` and `Set.wp_proof` take the call as a hypothesis (`featuregate.sprintfEnabled.law`,
`Proof/go_etcd_io/etcd/pkg/v3/featuregate/SprintfEnabled.lean`) and are not linked; their error cases are proved without
it. What the model lacks is the formatting, not the copy.

A proposed change of the fork logs `f.String()` instead (`p2-su-gatelog/2026-12-25`, not approved). With it `SetFromMap`
and `Set` are proved and linked, and the law is gone.

## Notes

`fmt.Sprintf("feature gates: %s", f.String())` would copy nothing (`String` loads the map and takes no lock) and is
within the model; the log line's text would change from Go's `map[...]` in braces to `key=value` pairs.
