# Axiom review input: `github_com.go_redis.redis.v8.wp_initialize'` under the fips140 condition

**Author's notes; independent review pending.** Written 2026-12-01 by the author of the axiom (helper
h46 of #76's track i76, branch `rabia-fips/2026-12-01`), as input for an `axiom`-skill review. The
verdict goes on mit-pdos/etcd-grove#76 (the project lead's decision, issue comment 7326991675).

## The axiom

`Proof/github_com/go_redis/redis/v8/Init.lean` (main tree; section variables `[GooseExts]
[GooseSemantics] [GooseInterp] [GoGlobalContext] {hlc : HasLC} {GF} [HeapGS hlc GF] [go.Semantics]`):

```lean
axiom wp_initialize' :
    (crypto.fips140.godebugFips140 = "" ∨ crypto.fips140.godebugFips140 = "off") →
    ∀ (get_is_pkg_init : GoString → IProp GF),
    GetIsPkgInitProp pkg_id.github_com.go_redis.redis.v8 get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }} (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.go_redis.redis.v8 }}
```

`crypto.fips140.godebugFips140` is Perennial's opaque text of the run's `fips140` GODEBUG setting
(`Perennial/TrustedCode/crypto/fips140.lean`; the condition is the body of Perennial's
`GodebugFips140Off`, written out: the decision wants no intermediate definition). The triple after the
condition is, word for word, the field of the class `InitHyp` it replaces for rabia (the class stays,
for quepaxa's statement only, until quepaxa is rewritten in this form).

Package fact (`Base.lean`): `define_is_pkg_init iprop(True)` and `build_get_is_pkg_init_wf`, so
`GetIsPkgInitProp redis g` is `g redis = isPkgInit redis ∧ True` and `isPkgInit redis` is `True`.
Translation: names and types only (`pkgImportedPkgs := []`; `initialize'` runs 50 opaque `X.init`).

## What it claims

When the `fips140` setting is unset or `off`, running go-redis v8.11.5's initialization (in Go: its
imports' initializers, then its own) returns without panicking, touches nothing a Lean resource owns,
and records the package with fact `True`.

## The Go evidence

- **The refutation of the axiom without the condition**:
  `notes/axiom-review/dsv-inits/github-com-go-redis-redis-v8.md` (2026-11-25, go1.27.3). go-redis
  imports `crypto/tls` (options.go, cluster.go, ...), which reaches `crypto/internal/fips140`, whose
  `init` (`src/crypto/internal/fips140/fips140.go:20-31`) panics on a setting other than `on`, `only`,
  `debug`, `off` or `""` (measured: `GODEBUG=fips140=bogus` panics before `main`, with only go-redis
  imported; unset, `off`, `on`, `only`, `debug` all ran). That review read every `func init` of the
  closure (~170 packages, `go list -deps`) and found no other environment-, GODEBUG- or file-dependent
  panic, and none in the default environment (its attacks 1 and 3); its attacks 2 and 4-8 (the fact,
  running twice, imports missing from the precondition, frame, cross-world, inconsistency) do not
  involve the setting and carry over unchanged.
- **The closure here** (2026-12-01, `examples/dsverify/rabia`, `go list -deps
  ./roles/server/layers/proxy`): `github.com/go-redis/redis/v8` v8.11.5 imports `crypto/tls` directly,
  and the proxy's closure holds `crypto/tls`, `crypto/fips140` and `crypto/internal/fips140`. The old
  review found go-redis the only untranslated package of rabia's closure reaching
  `crypto/internal/fips140` (zerolog, gogo `proto`/`gogoproto`, redis's `internal/proto`, `os/signal`
  do not).
- **The condition excludes the failing values.** With `""` or `off`, `crypto/internal/fips140`'s
  `init` takes the `case "off", ""` branch: it neither panics nor enables FIPS mode, and
  `crypto/internal/fips140/check`'s `init` returns at once (Perennial's `GodebugFips140Off` docstring,
  same reading). `on`, `only` and `debug` are excluded too: they do not panic in a normal build, but turn
  on FIPS mode, which the models do not describe (and with the `purego` tag the standard library is
  translated with, they panic: `fips140.Supported`).
- **The setting is fixed before the initializer.** Go reads it at `crypto/internal/fips140`'s `init`,
  before any of go-redis's own variables and before `main`; it is immutable (`internal/godebugs`:
  `Immutable: true`), so no later `os.Setenv("GODEBUG", ...)` changes it. Rabia's programs set no
  GODEBUG before that point (they run nothing before the package initializers).

## Where it is used

Rabia's statement `rabia_robust.spec` (`Rabia/Spec/rabia/examples/rabianet/TopLevelRobustness.lean`)
takes the same condition as its premise (every process launched with `fips140` unset or `off`; the model
has one `godebugFips140` for all machines); `rabia_robust` passes it (`hfips`) through
`ProgsLinked`/`BootLinked` to the generated `Init`s of `rabianet`, `roles/server` and its `proxy`
(`etc/gen-init.py`'s `FIPS_INITS`), where the proxy's initializer applies the axiom.

## Points for the reviewer

1. Whether a value other than the two allowed can still reach go-redis's init path in a way the
   condition misses: a `#`-pattern (`fips140=off#pattern`): the opaque is the text without the pattern
   (Perennial's docstring), and `crypto/internal/fips140` reads `#fips140`, which keeps the pattern out
   of the comparison only for `crypto/fips140`'s read; check that `off#...` takes the `"off"` branch.
2. The binary's default GODEBUG (go.mod's `go`/`godebug` lines, `//go:debug` directives) can set
   `fips140` too; the opaque is the setting in effect (Perennial's docstring), so the premise covers it,
   but it is worth confirming the deployment's `go.mod` sets none.
3. The quantification over every `GoGlobalContext`/`go.Semantics`, shared by every initializer axiom
   (not tried by the old review either).
