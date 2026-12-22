/-
**What `semver.StrictNewVersion` returns** (#102 item 11, 2026-12-22): `semver.parseStrict s`, a pure model of
semver v3.5.0's `StrictNewVersion` (`version.go:98-170`), which `semver.StrictNewVersion.spec` returns; proved of the
real code (`StrictNewVersion.lean`; until 2026-12-22 trusted text). Lean-first.

`StrictNewVersion(s)` accepts what `NewVersion(s)` accepts (`semver.parse`, `Parse.lean`) in the strict form
`X.Y.Z[-pre][+meta]`: no leading `v`, exactly three numbers, none with a leading zero; the fields are the same.
(`strings.SplitN(v, ".", 3)`'s first two parts must be all digits, so the first `-` and `+` are in the third, as
`parseFields` reads them; its metadata and prerelease checks, `validateMetadata` and `validatePrerelease`, are
`identsOk` and `preZerosOk`.)

Tested too: `examples/axiomcx/semverparse` (`TestStrictModelMatches`: this definition transliterated to Go, compared with
the real `StrictNewVersion` on edge cases, every string up to length 6 over `0 1 9 . - + v a`, and random
strings, all six fields).
-/
module

public import Proof.github_com.Masterminds.semver.v3.Parse

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace semver

/-- The numbers of `s`, as `parseFields` reads them of a string with no leading `v`: the dot-separated parts of
what precedes the first `-` of what precedes the first `+`. -/
def coreParts (s : GoString) : List (List w8) :=
  splitOn (W8 46) ((s.takeWhile (· ≠ W8 43)).takeWhile (· ≠ W8 45))

/-- The strict form's extra conditions (see the file header). -/
def strictShape (s : GoString) : Bool :=
  decide (s.head? ≠ some (W8 118) ∧ (coreParts s).length = 3 ∧
    ∀ g ∈ coreParts s, g.length ≤ 1 ∨ g.head? ≠ some (W8 48))

/-- **`semver.StrictNewVersion(s)`**: `some` of the version it returns, `none` if it returns an error
(`semver.StrictNewVersion.wp_proof`). -/
def parseStrict [GooseExts] (s : GoString) : Option github_com.Masterminds.semver.v3.Version :=
  if strictShape s then parse s else none

example : strictShape go!"3.8.0-alpha.0" = true := by decide
example : strictShape go!"1.2.3-a-b+c-d.01" = true := by decide
example : strictShape go!"v1.2.3" = false := by decide
example : strictShape go!"1.2" = false := by decide
example : strictShape go!"1.2.3.4" = false := by decide
example : strictShape go!"01.2.3" = false := by decide
example : strictShape go!"1.2-3.4" = false := by decide

end semver
end EtcdGrove
end Perennial
