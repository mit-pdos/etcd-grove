/-
Trusted code for `net/http`, in namespace `net.http` like the generated package
(`Code/net/http.toml`): its two `init` functions, as `opaque` bodies.
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace net.http

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `http2.go`'s `init` (`init.0`, go1.27.3):

```go
func init() {
	http2.LocalAddrContextKey = LocalAddrContextKey
	http2.NoBody = NoBody
}
```

Not translated (`net/http/internal/http2` is not translated; `NoBody` and `LocalAddrContextKey` are
skipped).

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of
the language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`). Goose's `Assumptions` pin the function table to it (`init.«0»_unfold :
FuncUnfold init.«0» [] init.«0».impl`), and the one claim made about it is the trust-boundary axiom
`init_0_implOk` (`Proof/net/http/Init.lean`): it returns. That axiom has a model: read this constant
as `λ: <>, #()` and it is the theorem `init_0_implOk_witness` (same file). -/
opaque init.«0».impl : val

/-- `servemux121.go`'s `init` (`init.1`, go1.27.3):

```go
func init() {
	if httpmuxgo121.Value() == "1" {
		use121 = true
		httpmuxgo121.IncNonDefault()
	}
}
```

Not translated (`internal/godebug` is not translated; `use121` is names-only, `httpmuxgo121`
skipped; the setting it reads is `godebugHttpmuxgo121`, `Proof/net/http/Boundary.lean`).

**An `opaque` body, not a model**, as `init.«0».impl`: pinned by `init.«1»_unfold`, and the one claim
made about it is the trust-boundary axiom `init_1_implOk` (`Proof/net/http/Init.lean`), with its
model `init_1_implOk_witness`. -/
opaque init.«1».impl : val

end code
end

end net.http

end Perennial
