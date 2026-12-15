/-
Trusted code for `github.com/dustin/go-humanize`, in namespace `github_com.dustin.go_humanize` like the generated package (`Code/github_com/dustin/go_humanize.toml`): its `init`
function, which the model skip (etcd-grove#32).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.dustin.go_humanize

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `si.go`'s `init` (go-humanize v1.1.0, the version etcd's `go.mod` pins): builds a character class from
the constant tables `siPrefixTable` and `siParseAliases` (a map: its range order varies between runs,
so the class's characters do too, never its meaning) and sets `riParseRegex` to its
`regexp.MustCompile`. It cannot panic: every such pattern is valid (a bracket expression of literal
prefix characters; every Go program importing go-humanize starts).
The model does nothing: the variables it writes are names-only (not allocated, read by no translated
code: `Code/github_com/dustin/go_humanize.toml`), so not running it is unobservable to the verified code (Go's own functions over them
are untranslated, specified by their trust-boundary specs). Until 2026-11-22 the trust-boundary axiom
`initFuncsOk` said it returns (etcd-grove#32). -/
def init.«0».impl : val :=
  λ: <>, #()

/-! (etcd-grove#94 N8, 2026-12-15, coordinator-E 7742572960) goose `trusted` (`Code/github_com/dustin/go_humanize.toml`): not translated.
Each is an `opaque` body, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`), to which the package's `Assumptions` pin the table entry (`FuncUnfold`/`MethodUnfold`). -/

/-- `bytes.go:113` (go-humanize v1.1.0) `func Bytes(s uint64) string`: `humanateBytes(s, 1000, sizes)`, the size in SI units (`"82 MB"`), through `fmt.Sprintf` and `math`'s floats.

**An `opaque` body, not a model.** Nothing here says what it does; the claim made about it is the
trust-boundary axiom `go_humanize.Bytes.implOk`, which has a model witness `go_humanize.Bytes.implOk_witness` (in the axiom's file). -/
opaque Bytes.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.dustin.go_humanize

end Perennial
