# semver: pin `NewVersion`'s result to a pure model (B7), APPLIED

**Status: applied 2026-12-04** (approved verbatim by coordinator-E, #50 7399957543, on branch `b7-semver/2026-12-04`; one technical addition: `semverAtMostServer` takes `[GooseExts]`, as `semver.Version` does, so `rqOk`, `rqOkM`, `rqShape`, `monitorReq`, `entryOk` and the lemmas over them that were outside a `GooseExts` section take it too; their text is otherwise unchanged). Below, the proposal as reviewed: **(Was: proposal for coordinator-E (#50), not applied.)** This is the trust-boundary restatement that
`notes/recover-proof.md`'s blocker B7 needs. Branch `b7-semver/2026-12-04` adds three things, and
nothing in the built tree imports any of them:

- the model `semver.parse`, in `Proof/github_com/Masterminds/semver/v3/Parse.lean` (a defs module,
  imported by nothing yet, compiled on the VM);
- the Go evidence, `examples/axiomcx/semverparse/`;
- this report.

The branch adds no axiom, and it changes no spec or axiom. The Lean text below is the restatement itself.

Reviewed against: semver v3.5.0 (`examples/go.mod`; `version.go`); etcd at the fork pin
`d60ae05955c4` (`server/etcdserver/version/downgrade.go:42-55`,
`server/etcdserver/api/membership/cluster.go:262-279` and `:589-619`, `server/storage/schema/membership.go:148-206`);
`lean` at `943bf10b58`.

## 1. The Go facts at the pin

- `NewVersion(v)` (`version.go:179`) returns `ErrVersionTooLong` if `len(v) > 256`. Otherwise, with
  `CoerceNewVersion` (default `true`), it returns `coerceNewVersion(v)`. That function matches
  `looseVersionRegex`, `^v?([0-9]+)(\.[0-9]+)?(\.[0-9]+)?(-([0-9A-Za-z\-]+(\.[0-9A-Za-z\-]+)*))?(\+([0-9A-Za-z\-]+(\.[0-9A-Za-z\-]+)*))?$`,
  then:
  - `strconv.ParseUint(_, 10, 64)` of each number: leading zeros are allowed, and the only bound is
    `< 2^64`;
  - a missing minor or patch is `0`;
  - `validatePrerelease` refuses a numeric identifier with a leading zero;
  - `validateMetadata` adds nothing to the regexp.

  The version keeps `original = v`. The strict path (`versionRegex`, used when `CoerceNewVersion` is false)
  is not taken. `CoerceNewVersion` is a skipped package variable (`Code/.../semver/v3.toml`), so no
  translated code can write it.
- `String()` (`version.go:340`) gives `"%d.%d.%d"`, then `-pre` and `+metadata` if they are non-empty
  (`semver.render`, proved).
- **There is no regexp-free path for etcd.** `StrictNewVersion` is hand-written (`SplitN`, `containsOnly`,
  `ParseUint`) and goose could translate it. But it accepts a different language (no `v`, no missing parts,
  no leading zeros), and etcd calls `NewVersion`/`MustParse`.
- **Translating `NewVersion` with only `FindStringSubmatch` trusted: feasible, but not worth it now.** The
  trusted piece would be the submatch function of one fixed pattern. That is the grammar `parseFields`
  writes out (the take-while splits, the identifier classes, the group shapes), so the trusted text would
  barely shrink. Only `ParseUint`'s overflow, `TrimPrefix`, the leading-zero check and the allocation would
  become verified. The cost is large:
  - a `regexp.Regexp` model and `MustCompile` in `init.1` (the trusted no-op `init` would have to really
    allocate the two regexps);
  - un-skipping `CoerceNewVersion` and `DetailedNewVersionErrors`, and an invariant that nothing writes them;
  - `fmt.Errorf("%w")` on the error arms.

  Perennial has no `regexp`.
- **A real quirk, not an etcd bug (`nonissues/etcd-cluster-version-string-reload-too-long.md`).** The
  `String()` of a parsed version can be longer than its input, by up to 4 bytes (+4 for missing minor and
  patch, -1 for the `v`, minus any leading zeros). So a valid 256-byte version can render to more than 256
  bytes, and that rendering does not parse. etcd saves `ver.String()` (`MustSaveClusterVersionToBackend`)
  and restarts through `MustParse(stored)` (`ClusterVersionFromBackend`). So a committed
  `ClusterVersionSet` of `"v1-" + "a"*253` passes `SetVersion` (it is below 3.8) and makes every later
  restart panic. The real etcd code shows it in `TestAtMostServerChain`. etcd never proposes such a version:
  only the monitor proposes, `Major.Minor.0`, and authenticated peers are trusted.

## 2. The vocabulary today

| name | where | kind |
|---|---|---|
| `apply.semverValid : GoString → Prop` | `apply/InvRequest.lean:241` | opaque ("`NewVersion` accepts") |
| `apply.semverAtMostServer : GoString → Prop` | `apply/InvRequest.lean:261` | opaque ("not above `3.8.0`") |
| `apply.semverNorm : GoString → GoString` | `apply/RestModel.lean:80` | opaque (`MustParse(v).String()`) |
| `apply.semverIsCore`, `apply.semverIs v s` | `apply/RestModel.lean:163,168` | opaque Iris core and `□` of it |
| `semver.render` | `semver/v3/Str.lean` | definition (`String()`, proved) |
| `version.svAccepts` | `Spec/.../version/MustDetectDowngrade.lean` | definition |
| `membership.rcVerSlot` | `membership/Defs.lean:188` | definition: `vp ↦□ x ∗ ⌜semverValid (render x)⌝` |
| axiom `semver.NewVersion.wp_proof` | `Proof/.../semver/v3/NewVersion.lean` | `∃ x, v ↦□ x ∗ semverIs v s` |
| axiom `semver.semverValid_simple` | `Proof/.../semver/v3/Simple.lean` | `semverSimple s → semverValid s` |

The trusted statements that mention the opaques (grep; `etc/tcb-report.py` cannot run here):

- **semverValid**:
  - the two axioms above;
  - `monitorReq` (`InvMonitors.lean:68`), inside the axiom `EtcdServer.monitorClusterVersions.wp_proof`
    (through `srvMonitorPermitM`; `publishV3`, which shares it, is proved and proposes member attributes only);
  - `clusterVerEntryOk`/`clusterVerLogOk` (`InvRest.lean:347`), premises of the axiom
    `membership.clusterImageOk_restModel.wp_proof`, of `bootClusterImageR` and of
    `bootstrapRestartBranch`'s contract;
  - the axiom `membership.RaftCluster.Recover.wp_proof` (through `clusterImageOk`), and the PROPOSED
    `Recover.specFolded`'s post (`semverValid (render x)`);
  - `verHdrOk` (rafthttp `Stream.lean:404`), in the specs of `serverVersion` and `streamReader.dial`
    (proved).
- **semverAtMostServer**:
  - `monitorReq`;
  - `clusterVerEntryOk`;
  - `isCluster`/`isClusterRest`'s `SetVersion` row (`apply/Contracts.lean:612,647`; `isClusterRest` is
    `bootOk`'s trusted `clusterApplyRest`).
- **semverNorm**: `restSetVersion` (`RestModel.lean:114`), which is in `isClusterRest`'s post and in
  `restModel`, and so in `clusterImageOk_restModel` (through `memBucketsOk`'s docstring).
- **semverIs**: the `NewVersion` axiom, and `isClusterRest`'s `SetVersion` row.

## 3. The restatement (option (b): definitions replace the four opaques)

The design pins `NewVersion`'s result to a pure model of the parser. The four opaques then become
definitions over that model, and `semverIs` goes away. The only new trusted text is the model, about
45 lines. Its every line is checked against Go by the differential test (section 4) and by the
`example`s in `Parse.lean`.

### 3.1 New: `Proof/github_com/Masterminds/semver/v3/Parse.lean` (on the branch, compiled)

`semver.isNumB`, `isIdentB`, `splitOn`, `decVal`, `numP`, `identsOk`, `preZerosOk`,
`parseFields : GoString → Option (w64 × w64 × w64 × GoString × GoString)` (needs no `GooseExts`, so
`decide` evaluates it), and

```lean
def parse [GooseExts] (s : GoString) : Option github_com.Masterminds.semver.v3.Version :=
  (parseFields s).map fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2, s⟩
```

There are 28 `decide` examples, each with the real `NewVersion`'s fields. They cover `v`, missing parts,
leading zeros, `2^64 - 1` and `2^64`, prereleases with `-`, metadata with leading zeros, every refusal
class, and 256 against 257 bytes. VM: `lake build Proof.github_com.Masterminds.semver.v3.Parse`, success,
no warning.

### 3.2 `version.svAccepts` moves down (unchanged text)

`svAccepts` moves from `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/MustDetectDowngrade.lean` to a
defs module `Proof/go_etcd_io/etcd/server/v3/etcdserver/version/Accepts.lean`, which imports
`CompareModel`. `MustDetectDowngrade.lean` and `apply/InvRequest.lean` import it. Its definition is
unchanged.

### 3.3 `apply/InvRequest.lean` (imports `Parse` and `Accepts`)

Before:

```lean
opaque semverValid : GoString → Prop
...
opaque semverAtMostServer : GoString → Prop
```

After (both docstrings keep their argument, minus "Opaque"):

```lean
/-- `version.Version` at the fork pin (`api/version/version.go`): this server's version, the string
`Recover` and `SetVersion` parse (`MustParse(version.Version)`; `api/v3/version`'s package fact). -/
def serverVersionStr [GooseExts] : GoString := go!"3.8.0-alpha.0"

/-- **`s` parses**: `semver.NewVersion(s)` returns a version (`semver.parseFields`, its model). -/
def semverValid (s : GoString) : Prop := (semver.parseFields s).isSome = true

/-- **The version `MustParse(s)` is not above this server's, and its `String()` parses back**:
`MustDetectDowngrade(lg, MustParse(version.Version), MustParse(s))` does not panic (`svAccepts`), and the
string `SetVersion` saves (`render x`, `semverNorm s`) is within `MaxVersionLen`, so the restart's
`ClusterVersionFromBackend` parses it (a 256-byte `s` with a `v` or missing parts renders longer:
`nonissues/etcd-cluster-version-string-reload-too-long.md`). [rest of today's docstring: the monitor
proposes `Major.Minor.0` of the members' minimum, or `3.0.0`, ...] -/
def semverAtMostServer [GooseExts] (s : GoString) : Prop :=
  ∃ x xs, semver.parse s = some x ∧ semver.parse serverVersionStr = some xs ∧
    version.svAccepts xs x ∧ (semver.render x).length ≤ 256
```

### 3.4 `apply/RestModel.lean`

Before:

```lean
opaque semverNorm : GoString → GoString
...
opaque semverIsCore (v : Loc) (s : GoString) : IProp GF
def semverIs (v : Loc) (s : GoString) : IProp GF := iprop(□ semverIsCore v s)
instance semverIs_persistent ...
```

After (`semverIsCore`, `semverIs` and `semverIs_persistent` are deleted):

```lean
/-- **`semver.MustParse(v).String()`**: the cluster version `SetVersion` saves for the request's
version `v` (`[]` if `v` does not parse: no caller reaches it, `MustParse` panics). -/
def semverNorm [GooseExts] (v : GoString) : GoString := ((semver.parse v).map semver.render).getD []
```

### 3.5 The axiom: `Spec/github_com/Masterminds/semver/v3/NewVersion.lean`

Before:

```lean
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜apply.semverValid s ∧ v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ apply.semverIs v s) ∨
      ⌜¬ apply.semverValid s ∧ err ≠ GoInterface.nil⌝ }}
```

After:

```lean
  {{ (v : Loc) (err : GoInterface), RET (PairV #v #err);
      (⌜v ≠ null ∧ err = GoInterface.nil⌝ ∗
        ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜semver.parse s = some x⌝) ∨
      ⌜semver.parse s = none ∧ err ≠ GoInterface.nil⌝ }}
```

Docstring: "...the version `semver.parse s` (`Parse.lean`: the regular expression, `ParseUint` and
`validatePrerelease` at `CoerceNewVersion`'s default, which no translated code can change), with `s` as
`original`; an error exactly when `parse s = none`."

`MustParse.spec` (proved, not trusted) is changed the same way: `apply.semverIs v s` becomes
`⌜semver.parse s = some x⌝`, and `semverValid`/`¬ semverValid` become `parse s ≠ none`/`= none` (or
`semverValid` is kept: it is now the definition). `MustParsePure.lean` follows.

### 3.6 `apply/Contracts.lean`: `isCluster` and `isClusterRest`, the `SetVersion` row (trusted in `isClusterRest`)

Before: `∀ (v : Loc) (s : GoString) (b : Bool) ..., {{ ... ∗ ⌜v ≠ null⌝ ∗ semverIs v s ∗ ⌜semverAtMostServer s⌝ ∗ RO r }}`.

After: `∀ (v : Loc) (x : Version) (s : GoString) (b : Bool) ..., {{ ... ∗ ⌜v ≠ null⌝ ∗ v ↦□ x ∗ ⌜semver.parse s = some x⌝ ∗ ⌜semverAtMostServer s⌝ ∗ RO r }}`.
The post is unchanged (`restSetVersion b s r`, now with `semverNorm s = render x` by definition).

### 3.7 `semver.semverValid_simple` retires

Its six uses (rafthttp: `minClusterVersion`, `checkVersionCompatibility` twice, `serverVersion`,
`streamHandler.ServeHTTP`, `streamReader.dial`) are on literals. Each
`semver.semverValid_simple _ (by decide)` becomes `(by decide : apply.semverValid go!"…")`. `parseFields`
decides: `Parse.lean` checks `"3.8.0-alpha.0"`, `"2.0.0"` and `"3.0.0"`. `Simple.lean` (`semverSimple`
and the axiom) is then unused and goes.

## 4. Evidence: `examples/axiomcx/semverparse` (`go test`, passes)

`parseModel` is `parseFields`/`parse` transliterated line for line. Run 2026-12-04 at go1.27.3 against
Masterminds v3.5.0 and etcd at the fork pin:

```
TestModelMatchesNewVersion   149419 accepted, 650259 refused, all agree   (all six fields)
TestRenderRoundTrip          149008 round trips, 411 strings whose String() exceeds 256 bytes
TestNotRenderIdempotentPastLimit   "v1-"+253a (256 B) renders to 259 B; NewVersion: ErrVersionTooLong
TestAtMostServerChain        40 admitted, 8 valid but refused; long version panics at ClusterVersionFromBackend
TestMonitorProposalsAdmitted 3.0.0, 3.8.0, 3.6.0, 3.7.0 admitted; 3.8.1, 3.9.0, 4.0.0 refused (SetVersion panics)
ok  	github.com/mit-pdos/etcd-grove/examples/axiomcx/semverparse	4.254s
```

The inputs are:

- about 100 edge cases: `v`, `V`, `vv`, missing parts, leading zeros everywhere, `2^64 ± 1`, 40-digit
  zero-padded numbers, empty and `..` identifiers, `+` in metadata, `-` in a prerelease, `_`, spaces,
  `\n`, NUL, non-ASCII digits, `\xff`, and lengths 255, 256 and 257 in several shapes;
- every string of length 6 or less over `0 1 9 . - + v a` (299593 strings);
- 300000 random strings from pieces, some 60 to 100 pieces long;
- 200000 version-shaped strings with prereleases and metadata of up to 250 bytes, which reach both sides
  of the limit.

`TestAtMostServerChain` runs etcd's real code on each version: `semver.MustParse`, `MustDetectDowngrade`,
`MustSaveClusterVersionToBackend` on a real bbolt backend, `ClusterVersionFromBackend`, then
`MustDetectDowngrade` again. Then it checks facts 1 and 2 on the loaded value.

How far the evidence goes: the Go transliteration is what the test checks against Masterminds. The Lean
text agrees with the transliteration on the 28 `decide` examples, by reading, but not by proof.

## 5. How facts 1 and 2 follow (lemmas to prove, none trusted)

- **L1** `parseFields_wf`: `parseFields s = some (a, b, c, p, m)` implies
  `(p = [] ∨ identsOk p ∧ preZerosOk p) ∧ (m = [] ∨ identsOk m)`.
- **L2** `parse_render`: if `x`'s `pre'`/`metadata'` are as in L1 and `(render x).length ≤ 256`, then
  `parse (render x) = some { x with original' := render x }`. The ingredients:
  - `decimalNat` gives digits without leading zeros, with `decVal (decimalNat n) = n` for `n < 2^64`;
  - a rendering has no `+` before the metadata and no `-` before the prerelease;
  - `splitOn '.'` of `a.b.c`, with digit-only parts, is `[a, b, c]`;
  - a rendering starts with a digit, so it does not start with `v`.
- **L3**: `semver.lessThan y { x with original' := o } ↔ semver.lessThan y x` (`compare` reads no
  `original'`: `rfl`).

`Recover`'s proof gets the stored string from B6's restated `memBucketsOk`. Its cluster clause should say:
the bucket holds `clusterVersionKey ↦ semverNorm v` with `semverValid v ∧ semverAtMostServer v`, or no
version. That is what `restModel` and `clusterVerEntryOk` give. With it:

- **The stored string parses.** `semverAtMostServer v` gives `x` with `parse v = some x`, `svAccepts xs x`
  and `|render x| ≤ 256`. The stored string is `semverNorm v = render x`. By L2,
  `parse (render x) = some x₂` with `x₂ = { x with original' := render x }`, so `ClusterVersionFromBackend`'s
  `MustParse` returns `x₂` and does not panic.
- **Fact 1.** `Recover`'s `MustParse(version.Version)` returns `xs'` with
  `parse "3.8.0-alpha.0" = some xs'`, so `xs' = xs`. Then `svAccepts xs x₂` follows from `svAccepts xs x`
  by L3. `MustDetectDowngrade.spec` applies.
- **Fact 2.** `render x₂ = render x` (`render` reads no `original'`), and L2 gives
  `semverValid (render x₂)`. `rcVerSlot` holds.

## 6. The trust delta

- **Opaques removed (4):**
  - `apply.semverValid`, `apply.semverAtMostServer`, `apply.semverNorm`: each becomes a definition;
  - `apply.semverIsCore`: deleted, together with the definition `semverIs`.
- **Axioms removed (1):** `semver.semverValid_simple`.
- **Axioms changed (1):** `semver.NewVersion.wp_proof`. It is stronger: it pins the version and the error
  condition to the model.
- **Trusted definitions added:** `semver.parse` and its helpers (about 45 lines), and
  `apply.serverVersionStr`. `version.svAccepts` moves, with its text unchanged.

**Statements whose meaning changes.** Each is now a concrete claim where it was a claim about an opaque
with a docstring meaning:

1. **The axiom `semver.NewVersion.wp_proof`.** Which version it returns is now stated (that is the point).
2. **The axiom `EtcdServer.monitorClusterVersions.wp_proof`**, through `monitorReq`. A proposed version must now parse in the model, satisfy `svAccepts` against
   `"3.8.0-alpha.0"`, **and render within 256 bytes**. The last conjunct is new. It is true: the monitor
   proposes `semver.Version{Major, Minor}.String()` (`3.0.0` or `3.8.0` in the one-binary deployment, at
   most 43 bytes for any two `uint64`s).
3. **The axiom `membership.clusterImageOk_restModel.wp_proof`** (premise `clusterVerLogOk`). Its premise is
   now stronger (the length conjunct), and its `semverNorm` is concrete. Today's text is **false at the
   statement level**: a log with `ClusterVersionSet "v1-" + "a"*253` meets `semverValid ∧ semverAtMostServer`
   as their docstrings define them. Yet its image makes `Recover` panic (`ClusterVersionFromBackend`;
   `TestAtMostServerChain`), and `memBucketsOk` with `Recover.wp_proof` claim it does not. No program
   reaches it: only the monitor's proposals are committed, and the audit row's note applies (the conclusion
   is usable only with the apply thread's resources). The restatement closes it.
4. **The axiom `membership.RaftCluster.Recover.wp_proof`** (through `clusterImageOk`), and the PROPOSED
   `specFolded`'s `semverValid (render x)`: now concrete. True under 3, as section 5 derives.
5. **`isClusterRest`** (`bootOk`'s trusted `clusterApplyRest`), the `SetVersion` row:
   - the premise is now `v ↦□ x ∗ parse s = some x` (was `semverIs v s`) plus the concrete
     `semverAtMostServer s`, which means one more premise (the length);
   - the post saves `render x`.

   This matches Go: `MustDetectDowngrade(sv, ver)` panics iff `New(3,8,0,"","").LessThan(x)`, which
   `svAccepts` excludes, and `MustSaveClusterVersionToBackend` writes `ver.String()`.
6. **The premises `clusterVerLogOk` of `bootClusterImageR` and of `bootstrapRestartBranch`'s contract, and
   `verHdrOk`** (rafthttp): now concrete, with the same intent.

When etcd's version moves at a pin bump, `serverVersionStr` must move with `api/v3/version`'s package
fact. `Recover`'s proof would then no longer match the parse of the global, so a stale literal shows up
there.

## 7. Axiom review (the `axiom` skill, on the restatement)

**Verdict: survives, with two caveats.** No counterexample was found, so no Lean counterexample was built.

Attacks tried:

1. **The model disagrees with `NewVersion`** (a false pure fact: a program would compare `v.Major()` with
   the model's value and panic). This is the differential test of section 4: about 800k inputs, the
   exhaustive set up to length 6, and the boundary shapes. It found no disagreement on success, on failure
   or on any field. Some properties of Go's regexp that the model relies on were checked as edge cases:
   - it works on runes, and an invalid byte becomes `U+FFFD`, which matches no class (`\xff` and `é` are
     refused by both);
   - `$` matches only at the end (`"1.2.3\n"` is refused by both);
   - the leftmost-first submatch semantics cannot split differently: the grammar is unambiguous, because
     the numbers stop at the first `-`/`+`, the prerelease at the first `+`, and the `v` is forced.
2. **`CoerceNewVersion = false`** (a program sets it, then parses `"01.2.3"`; the strict path refuses it
   and the axiom says it parses). Blocked: the variable is a goose `[[skip]]`, and goose refuses a
   reference from translated code. Today's axiom had the same caveat (`notes/audit.md`, `semver.MustParse`:
   "with etcd's default `CoerceNewVersion`"). **Caveat 1:** the model holds only while nothing in the
   deployment writes the variable.
3. **Ownership and persistence**: unchanged from today (`v ↦□ x` of a fresh allocation).
4. **A cross-world entailment** (the 2026-11-17 lesson). There is none any more. The opaque Iris core
   `semverIsCore v s` over a location is gone, and `parse s = some x` is a Lean fact about values.
5. **The consumers.** A program that would get from the new text a no-panic proof that Go refutes:
   - `SetVersion` with a version above 3.8: excluded by `svAccepts`;
   - a long version: the restart's panic is excluded by the length conjunct;
   - `version.Cluster(ver.String())` in `SetVersion`'s logs: proved for every `semverStr`;
   - a monitor proposal outside the definition: the monitor's `Major.Minor.0` meets it (attack 2 of
     section 6, item 2).
   
   Nothing found.
6. **The Lean transliteration differs from the Go one.** **Caveat 2:** they agree on 28 `decide`
   examples and by reading, but not by proof. A real Go-side reader (`parseFields` extracted, or a
   checker over the test's corpus compiled to Lean `example`s) would close it. This is cheap to add if
   the coordinator wants it: generate `example : parseFields go!"…" = …` lines from the test's corpus.

Found along the way, on today's text: attack 5's long-version case refutes `clusterImageOk_restModel` +
`Recover` at the statement level (section 6, item 3). It is not reachable by a program. It is recorded
here and in `notes/audit.md`'s row.
