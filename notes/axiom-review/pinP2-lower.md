# pinP2 helper "lower": witnesses for `strings.ToLower` and `fmt.Sscanf` (etcd-grove#94, 2026-12-16)

These three axioms had no witness. `notes/axiom-review/pinP-e1.md` filed them as option (a). Each now has a
`<axiom>_witness` theorem: the axiom's statement with Perennial's `opaque` body replaced by a closed GooseLang
term, a `def`/`abbrev` taking only `[GooseExts] [GoGlobalContext]`. Its hypotheses are the axiom's binders,
the goose-generated classes and `go.Semantics`. It drops the axiom's `[strings.Assumptions]` or
`[fmt.Assumptions]`; it adds none. `#print axioms` of each gives `[propext, Classical.choice, Quot.sound]`.

No predicate was set to `True`. No spec, statement or caller changed: no classes added, no callers adjusted.
None of the three axioms was found false of Go.

| axiom | outcome | witness | closed body |
|---|---|---|---|
| `EtcdGrove.strings.ToLower.implOk` | witnessed | `strings.ToLower.implOk_witness` (`Proof/strings/ToLower.lean`) | `strings.ToLower.model` |
| `EtcdGrove.fmt.Sscanf.implOk` | witnessed | `fmt.Sscanf.implOk_witness` (`Proof/fmt/Sscanf.lean`) | `fmt.Sscanf.model` (`Proof/fmt/SscanfModel.lean`) |
| `EtcdGrove.fmt.SscanfWalName.implOk` | witnessed | `fmt.SscanfWalName.implOk_witness` (`Proof/fmt/SscanfWalName.lean`) | the same `fmt.Sscanf.model` |

## `strings.ToLower`

The model is `RecV "lower" "s" …`, a recursion over the bytes. It computes `strings.lowerM`:

- `A`-`Z` become `a`-`z`;
- `C4 B0` (U+0130 `İ`) becomes `i`, and `E2 84 AA` (U+212A KELVIN SIGN) becomes `k`;
- every other byte is copied.

`strings.lowersTo_lowerM` and `strings.lowerM_of_lowersTo` show that `lowerM s` is exactly the `w` that the
spec's `lowersTo` relates to `s` (for the inputs the spec constrains). The post therefore holds as an iff,
not as a degenerate case.

Go evidence (go1.26.11):
- `strings/strings.go:726`: `ToLower`. `:728-761` is the ASCII path, which adds 32 to `A`-`Z`. Otherwise it
  calls `Map(unicode.ToLower, s)` (`:532`).
- `unicode/letter.go:279`: `ToLower`. It maps U+0130 to `i` and U+212A to `k`, the two non-ASCII runes
  whose lower case is ASCII. Those are the only cases the spec distinguishes (`Proof/strings/Lower.lean`).

Reaching the real `ToLower` through Perennial's translation is not cheap. `Perennial/TrustedCode/strings.lean`
keeps it trusted because `Map`'s `b.Grow` overflows at lengths the semantics does not bound. Perennial was
not changed.

## `fmt.Sscanf` (both axioms, one body)

`fmt.Sscanf.model` dispatches on the format string:

- `"%d"`: it loads `a[0]` and type-asserts it to `*int`. `fmt.parseIntV` then skips ASCII spaces, takes an
  optional sign and a run of decimal digits, and checks the range. The value is stored only on success,
  which returns `(1, nil)`; a failure returns `(0, err)` with a non-nil `err`. `fmt.wp_parseInt` proves
  that `ok` holds iff `fmt.scanInt s = some v`, with `sint.Z v` equal to the parsed value.
- `"%016x-%016x.wal"`: it loads and type-asserts the two `*uint64` operands. `fmt.walV` parses two runs of
  1-16 hexadecimal digits (a 17th digit fails), the literal `-` between them, and a `.wal` prefix of the
  rest. Both values are stored only on success, which returns `(2, nil)`. `fmt.wp_wal` relates the result
  to `fmt.walCore`, which is `fmt.scanWalName` without its two `.unknown` (Go space rule) cases
  (`fmt.scanWalName_core`).
- any other format: `(0, err)`.

These are the real posts (E 7742502006): `%d` parses decimal exactly where `scanInt` is defined, and the WAL
format yields exactly the values of `scanWalName` where it is `.ok`.

The model is deliberately narrower than Go in two places, both outside what the axioms' posts constrain:

- Where `mayBeSpace` holds (non-ASCII-space whitespace), `scanWalName` is `.unknown` and the axiom
  promises nothing, so the model simply fails there.
- On a failed WAL parse the model stores neither value. Go may already have stored the first one, but the
  axiom's post fixes no values on an error.

Go evidence (go1.26.11 `fmt/scan.go`):
- `:113`: `Sscanf`.
- `:1181`: `doScanf`. It calls `SkipSpace` before a verb other than `%c` (`:1212-1213`).
  `:1202-1207` parse the width, with `hugeWid` (`:937`) when absent.
- `:1100`: `advance`. It matches the literals `-` and `.wal` rune by rune, and an EOF fails (`mustReadRune`).
- `:420`: `SkipSpace`.
- `:638`: `scanInt`. It runs `SkipSpace`, `notEOF`, `getBase` (`:569`), `accept(sign)`, `scanNumber`
  (`:588`) and `strconv.ParseInt`, whose out-of-range error is caught.
- `:671`: `scanUint`, for `%x`.
- `:561-562`: the decimal and hexadecimal digit sets.
- `:953`: `scanOne`. It assigns `*v` only after the parse returns (`:975-976`: `*v = int(s.scanInt(verb,
  intBits))`); a parse error panics out before the store.

Files: `Proof/fmt/SscanfModel.lean` (new, a defs module), and the witnesses appended to
`Proof/fmt/Sscanf.lean` and `Proof/fmt/SscanfWalName.lean`, which now import it.

Checks:
- Lake build on the VM of `Proof.fmt.SscanfModel`, `Proof.fmt.Sscanf`, `Proof.fmt.SscanfWalName` and
  `Proof.strings.ToLower`: no warnings.
- `etc/tier-check.py --check`: ok.
- `#print axioms` of all three witnesses (above).
