/-
Trusted code for `github.com/Masterminds/semver/v3`, in namespace `github_com.Masterminds.semver.v3` like the generated package (`Code/github_com/Masterminds/semver/v3.toml`): its `init`
functions, which the models skip (etcd-grove#32).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace github_com.Masterminds.semver.v3

noncomputable section
section code
variable [GooseExts] [GoGlobalContext]

/-- `constraints.go`'s `init` (semver v3.5.0, the version etcd's `go.mod` pins): sets `constraintOps` to a
map literal of the 13 operators' functions, and `constraintRegex`, `constraintRangeRegex`,
`findConstraintRegex` and `validConstraintRegex` to `regexp.MustCompile` of `fmt.Sprintf`s of
constant patterns (`ops`, `cvRegex`). It cannot panic: the map's keys are distinct constants, and
`MustCompile` panics only on an invalid pattern, which these constant ones are not (every Go program
importing semver starts).
The model does nothing: the variables it writes are names-only (not allocated, read by no translated
code: `Code/github_com/Masterminds/semver/v3.toml`), so not running it is unobservable to the verified code (Go's own functions over them
are untranslated, specified by their trust-boundary specs). Until 2026-11-22 the trust-boundary axiom
`initFuncsOk` said it returns (etcd-grove#32). -/
def init.«0».impl : val :=
  λ: <>, #()

/-- `version.go`'s `init` (semver v3.5.0): sets `versionRegex` and `looseVersionRegex` to
`regexp.MustCompile` of the constant patterns `"^" + semVerRegex + "$"` and
`"^" + looseSemVerRegex + "$"`. It cannot panic: the patterns are valid constants (every Go program
importing semver starts).
The model does nothing: the variables it writes are names-only (not allocated, read by no translated
code: `Code/github_com/Masterminds/semver/v3.toml`), so not running it is unobservable to the verified code (Go's own functions over them
are untranslated, specified by their trust-boundary specs). Until 2026-11-22 the trust-boundary axiom
`initFuncsOk` said it returns (etcd-grove#32). -/
def init.«1».impl : val :=
  λ: <>, #()

/-- semver v3.5.0 `version.go:176` `func NewVersion(v string) (*Version, error)`: `ErrVersionTooLong` past
`MaxVersionLen`; else, at `CoerceNewVersion`'s default (true), `coerceNewVersion(v)` (`version.go:249`):
`looseVersionRegex.FindStringSubmatch(v)`, `strconv.ParseUint` of the numbers, `validatePrerelease` and
`validateMetadata`, and a fresh `&Version{...}` or an error. (etcd-grove#94 batch S, 2026-12-16: goose `trusted`;
until then names-only.)

**An `opaque` body, not a model.** Nothing here says what it does: it is an uninterpreted constant of the
language, the same in every `go.Semantics` instance (it takes no `GoLocalContext` and no
`GoSemanticsFunctions`); the package's `Assumptions` pin the table entry to it, and the claim made about it is
the trust-boundary axiom `semver.NewVersion.implOk` (`Proof/github_com/Masterminds/semver/v3/NewVersion.lean`). -/
opaque NewVersion.impl [GooseExts] [GoGlobalContext] : val

/-- semver v3.5.0 `version.go:98` `func StrictNewVersion(v string) (*Version, error)`: `ErrEmptyString`,
`ErrVersionTooLong` past `MaxVersionLen`, `ErrInvalidSemVer` unless `strings.SplitN(v, ".", 3)` has three parts;
the third part's metadata (after `+`, `validateMetadata`) and prerelease (after `-`, `validatePrerelease`); the three
numbers' digits, no leading zero, `strconv.ParseUint`; a fresh `&Version{...}` or an error. (#102 item 11,
2026-12-22: goose `trusted`; until then names-only.)

**An `opaque` body, not a model** (as `NewVersion.impl`): the claim made about it is the trust-boundary axiom
`semver.StrictNewVersion.implOk` (`Proof/github_com/Masterminds/semver/v3/StrictNewVersion.lean`). -/
opaque StrictNewVersion.impl [GooseExts] [GoGlobalContext] : val

end code
end

end github_com.Masterminds.semver.v3

end Perennial
