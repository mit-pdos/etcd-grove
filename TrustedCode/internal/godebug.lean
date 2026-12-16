/-
Trusted code of `internal/godebug` (namespace of the generated package; project etcd of `etc/goose.py`,
`Code/internal/godebug.toml`): the `opaque` bodies of `Setting.Value` and `Setting.IncNonDefault`, which
`net/url`'s translated `parseHost` calls, and the model of the package's `init` (etcd-grove#94 pinC boot,
2026-12-16).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace internal.godebug
section code

/-- `(*Setting).Value() string` (go1.27.3 `internal/godebug/godebug.go:157`): the setting's current value, looked up
once in the `$GODEBUG` cache (`lookup`, panicking for a name `internal/godebugs` does not list) and then read from its
atomic pointer (with the `bisect` stack check). `net/url`'s `parseHost` reads `urlstrictcolons.Value()` (`url.go`).
**An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language,
the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated
`Assumptions` pin the method table (its `_unfold` field), so that no instance can bind the method to another body
(pin gate, etcd-grove#94). Nothing is claimed about it: `url.Parse.spec`'s premise excludes the branch of `parseHost`
that calls it (`Proof/net/url/Defs.lean`, `parseOk`). Until 2026-12-16 names-only (the entry free). -/
opaque Setting.Value.impl [GooseExts] [GoGlobalContext] : val

/-- `(*Setting).IncNonDefault()` (go1.27.3 `internal/godebug/godebug.go:121`): registers the setting's
non-default-behavior metric once (`register`, panicking for an opaque or unlisted setting) and increments its counter.
`net/url`'s `parseHost` calls `urlstrictcolons.IncNonDefault()`. **An `opaque` body, not a model**, as `Value`'s:
nothing here says what it does, and nothing is claimed about it. Until 2026-12-16 names-only (the entry free). -/
opaque Setting.IncNonDefault.impl [GooseExts] [GoGlobalContext] : val

/-- The package's `init` (go1.27.3 `internal/godebug/godebug.go:217`):
```go
func init() {
	setUpdate(update)
	setNewIncNonDefault(newIncNonDefault)
}
```
`setUpdate` and `setNewIncNonDefault` are `go:linkname`s into the runtime (no Go body): they hand it `update` (called
on every `$GODEBUG` change, it refreshes the settings' cached values) and `newIncNonDefault` (the runtime's own
non-default counters). Neither call can panic or block, and the hooks act only on the settings' cache and the
runtime's metrics, which only `Setting.Value`/`IncNonDefault` and `runtime/metrics` read: the first two are `opaque`
here (nothing is claimed about them), and nothing translated reads the third. So the model does nothing: no claim of
a verified program can depend on the hooks being installed. It is what importing the package runs, since `net/url`
imports it (`Code/net/url.toml`, etcd-grove#94 pinC boot, 2026-12-16; until then not imported, its initializer never
ran). -/
def init.«0».impl [GooseExts] [GoGlobalContext] : val :=
  λ: <>, #()

end code
end internal.godebug

end Perennial
