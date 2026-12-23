/-
Trusted code of `internal/godebug` (namespace of the generated package; project etcd of `etc/goose.py`,
`Code/internal/godebug.toml`): the model of the package's `init` (etcd-grove#94 pinC boot, 2026-12-16). `Setting.Value`
and `Setting.IncNonDefault`, until 2026-12-22 `opaque` bodies here, are the Go model `models/internal/godebug`
(#102 item 9).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace internal.godebug
section code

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
runtime's metrics, which only `Setting.Value`/`IncNonDefault` and `runtime/metrics` read: the model of the first two
reads the environment itself (`models/internal/godebug/model.go`), and nothing translated reads the third. So the model does nothing: no claim of
a verified program can depend on the hooks being installed. It is what importing the package runs, since `net/url`
imports it (`Code/net/url.toml`, etcd-grove#94 pinC boot, 2026-12-16; until then not imported, its initializer never
ran). -/
def init.«0».impl [GooseExts] [GoGlobalContext] : val :=
  λ: <>, #()

end code
end internal.godebug

end Perennial
