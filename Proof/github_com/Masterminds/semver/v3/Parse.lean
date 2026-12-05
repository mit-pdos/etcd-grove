/-
**What `semver.NewVersion` returns** (B7, 2026-12-04, `notes/axiom-review/semver-parse.md`, approved
by coordinator-E on #50): `semver.parse s`, a pure model of semver v3.5.0's `NewVersion`
(`version.go:179-305`) at its defaults (`CoerceNewVersion = true`, so `coerceNewVersion`), which
`semver.NewVersion`'s trust-boundary spec returns; trusted text. Lean-first.

`NewVersion(s)` refuses a string longer than `MaxVersionLen` (256 bytes); else it matches
`looseVersionRegex`, `^v?([0-9]+)(\.[0-9]+)?(\.[0-9]+)?(-([0-9A-Za-z\-]+(\.[0-9A-Za-z\-]+)*))?(\+([0-9A-Za-z\-]+(\.[0-9A-Za-z\-]+)*))?$`,
parses each number with `strconv.ParseUint(_, 10, 64)` (leading zeros allowed: below `2^64` is the
only bound), a missing minor or patch being `0`, and refuses a prerelease with a numeric identifier
that has a leading zero (`validatePrerelease`; `validateMetadata` checks nothing the expression did
not). The version keeps `s` as `original`. The expression is unambiguous: an optional `v` (forced when
`s` starts with one, a number being required next), then, up to the first `+` (the prerelease and
the metadata have none), the numbers up to the first `-` (they have none), the prerelease after it,
and the metadata after the `+`. `parse` follows that reading.

Evidence: `examples/axiomcx/semverparse` (the definition transliterated to Go, compared with the real
`NewVersion` by its `go test` on edge cases, every string up to length 6 over `0 1 9 . - + v a`, and
500000 random strings, all six fields); the `example`s below are the Lean side of the
transliteration on edge cases, with the fields the real `NewVersion` gives. The Lean text and the
Go transliteration agree on those examples and by reading, not by proof (the review's caveat 2).
-/
module

public import Proof.github_com.Masterminds.semver.v3.Str

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace semver

/-- `[0-9]`. -/
def isNumB (c : w8) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- `[0-9A-Za-z-]`. -/
def isIdentB (c : w8) : Bool :=
  decide (isNumB c = true ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    c.toNat = 45)

/-- `l` split at each `sep` (Go's `strings.Split` on one byte: `[[]]` for `[]`). -/
def splitOn (sep : w8) : List w8 → List (List w8)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitOn sep cs
    else match splitOn sep cs with
      | [] => [[c]]
      | g :: gs => (c :: g) :: gs

/-- The value of a run of decimal digits. -/
def decVal (ds : List w8) : Nat := ds.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- A version number: `[0-9]+` whose value `strconv.ParseUint(_, 10, 64)` accepts. -/
def numP (ds : List w8) : Option w64 :=
  if ds ≠ [] ∧ ds.all isNumB ∧ decVal ds < 2 ^ 64 then some (W64 (decVal ds : Int)) else none

/-- The expression's `[0-9A-Za-z-]+(\.[0-9A-Za-z-]+)*`: non-empty dot-separated identifiers. -/
def identsOk (s : List w8) : Bool :=
  (splitOn (W8 46) s).all fun g => decide (g ≠ [] ∧ g.all isIdentB = true)

/-- `validatePrerelease`'s check beyond the expression: no numeric identifier with a leading zero. -/
def preZerosOk (s : List w8) : Bool :=
  (splitOn (W8 46) s).all fun g =>
    decide (g.all isNumB = false ∨ g.length ≤ 1 ∨ g.head? ≠ some (W8 48))

/-- **The fields `semver.NewVersion(s)` parses** (see the file header): `some (major, minor, patch,
pre, metadata)` of the version it returns, `none` if it returns an error. -/
def parseFields (s : GoString) : Option (w64 × w64 × w64 × GoString × GoString) :=
  if 256 < s.length then none else
  let t := if s.head? = some (W8 118) then s.tail else s
  let a := t.takeWhile (· ≠ W8 43)
  let core := a.takeWhile (· ≠ W8 45)
  let pre := a.drop (core.length + 1)
  let bld := t.drop (a.length + 1)
  let nums := (splitOn (W8 46) core).map numP
  if nums.length ≤ 3 ∧ nums.all Option.isSome = true ∧
      (core.length < a.length → identsOk pre = true ∧ preZerosOk pre = true) ∧
      (a.length < t.length → identsOk bld = true) then
    some ((nums.getD 0 none).getD (W64 0), (nums.getD 1 none).getD (W64 0),
      (nums.getD 2 none).getD (W64 0), if core.length < a.length then pre else [],
      if a.length < t.length then bld else [])
  else none

/-- **`semver.NewVersion(s)`**: `some` of the version it returns (`parseFields`, and `s` as
`original`), `none` if it returns an error. Trusted (`semver.NewVersion.spec` returns it); its
evidence is `examples/axiomcx/semverparse` (`go test`: its transliteration of this model agrees with
the real `NewVersion`) and its review `notes/axiom-review/semver-parse.md`. Holds at
`CoerceNewVersion`'s default, which no translated code can change. -/
def parse [GooseExts] (s : GoString) : Option github_com.Masterminds.semver.v3.Version :=
  (parseFields s).map fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2, s⟩

-- Accepted, with the fields the real `NewVersion` gives (`examples/axiomcx/semverparse`).
example : parseFields go!"3.8.0-alpha.0" = some (W64 3, W64 8, W64 0, go!"alpha.0", []) := by decide
example : parseFields go!"3.0.0" = some (W64 3, W64 0, W64 0, [], []) := by decide
example : parseFields go!"2.0.0" = some (W64 2, W64 0, W64 0, [], []) := by decide
example : parseFields go!"v1.2" = some (W64 1, W64 2, W64 0, [], []) := by decide
example : parseFields go!"1" = some (W64 1, W64 0, W64 0, [], []) := by decide
example : parseFields go!"01.02.003" = some (W64 1, W64 2, W64 3, [], []) := by decide
example : parseFields go!"1.2.3-a-b+c-d.01" = some (W64 1, W64 2, W64 3, go!"a-b", go!"c-d.01") := by
  decide
example : parseFields go!"1.2.3--" = some (W64 1, W64 2, W64 3, go!"-", []) := by decide
example : parseFields go!"1-2" = some (W64 1, W64 0, W64 0, go!"2", []) := by decide
example : parseFields go!"1.2.3-0.01a" = some (W64 1, W64 2, W64 3, go!"0.01a", []) := by decide
example : parseFields go!"18446744073709551615.0.0" =
    some (W64 18446744073709551615, W64 0, W64 0, [], []) := by decide

-- Refused, as by the real `NewVersion`.
example : parseFields go!"" = none := by decide
example : parseFields go!"v" = none := by decide
example : parseFields go!"V1" = none := by decide
example : parseFields go!"vv1" = none := by decide
example : parseFields go!"1." = none := by decide
example : parseFields go!"1..2" = none := by decide
example : parseFields go!"1.2.3.4" = none := by decide
example : parseFields go!"1.2.3-" = none := by decide
example : parseFields go!"1.2.3+" = none := by decide
example : parseFields go!"1.2.3-01" = none := by decide
example : parseFields go!"1.2.3-a..b" = none := by decide
example : parseFields go!"1.2.3+a+b" = none := by decide
example : parseFields go!"1.2.3-a_b" = none := by decide
example : parseFields go!" 1.2.3" = none := by decide
example : parseFields go!"18446744073709551616.0.0" = none := by decide

-- The length limit: 256 bytes parse, 257 do not.
set_option maxRecDepth 20000 in
example : (parseFields (go!"1.2.3-" ++ List.replicate 250 (W8 97))).isSome = true := by decide
set_option maxRecDepth 20000 in
example : parseFields (go!"1.2.3-" ++ List.replicate 251 (W8 97)) = none := by decide


end semver
end EtcdGrove
end Perennial
