/-
Trusted code for the Go `net/url` package (Go 1.27.3), in namespace `net.url` like the generated
package (`Code/net/url.toml`): the initializer of `urlstrictcolons`, which `parseHost` reads.

It also imports the names-only translations of `internal/godebug` and `net/netip`: `parseHost`'s
body names `godebug.Setting`'s `Value` and `IncNonDefault` and `netip.ParseAddr`/`Addr.Is4`, but
`net/url`'s configuration keeps neither package among its imports (their initializers do not run,
as before `parseHost` was translated: `internal/godebug`'s `init` hands the runtime its update hook,
`net/netip`'s calls `unique.Make`), so the generated module does not import them and resolves the
names through this one. Every call of theirs is on a branch `url.Parse.spec`'s premise excludes
(`Proof/net/url/Defs.lean`, `parseOk`): a call of a names-only function is stuck.
-/
module

public import Perennial.Golang.Defn.Pre
public import Code.internal.godebug
public import Code.net.netip

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace net.url
section code
variable [GooseExts] [GoGlobalContext]

/-- `var urlstrictcolons = godebug.New("urlstrictcolons")` (`url.go`): `godebug.New` of a constant
name allocates a `*Setting` holding the name (the environment is read on the first `Value`, not
here), so the initializer terminates, cannot panic and has no effect beyond its variable. The model
does nothing and leaves the variable unallocated: a load of it is stuck. So a verified execution
never reads it (`parseHost` does only for an `http`/`https` host of two colons or more, which
`url.Parse.spec`'s premise excludes), and the no-op loses nothing a proof could use. (Until
2026-12-02 a `[[skip]]` entry of `Code/net/url.toml`, with this reason.) -/
def urlstrictcolons.init : val :=
  λ: <>, #()

end code
end net.url

end Perennial
