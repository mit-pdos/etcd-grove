# Request: four configuration changes for etcd's own start-up path (etcd-grove#102)

Nothing here is landed. Each part is on a pushed branch marked "proposal, not approved", with no baseline updated.
**All four enter the statements of `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust`**, because those statements contain the whole program, package initializers and function bodies included. (Measured with `Closure.lean` on built trees, each branch against its base.) So Frans is asked as well as E. No part adds an axiom or a `sorry`, and none adds a hypothesis to a top-level theorem.

| Part | Branch, sha | Trust rows | New names in the three statements |
|---|---|---|---|
| 1. logutil's logger constructors | `p2-su-logctor` `09e431e03db` | 16 | 9 |
| 2. `os.IsNotExist`, `grpclog.NewLoggerV2`, `zap.ReplaceGlobals` | `p2-su-cfg` `efa57589314` | 81 (16 are part 1's, moving again) | 17 |
| 3. `net.ParseIP`, `net/netip`, and our model of `unique` | `p2-su-parseip` `bc243135198` | 79, and 2 opaque bodies removed | 74 |
| 4. three package initializers | `p2-su-omit2` `602886a5d57` | 65 | 34 (71 in `k8s_robust`) |

The parts move many of the same axioms, so the row counts don't add up; the values are measured again as each part lands. Rows move because an axiom's fingerprint covers the packages it mentions, not because its text changed.

## 1. logutil's logger constructors
**Change** (`Code/go_etcd_io/etcd/client/pkg/v3/logutil.toml`): translate `CreateDefaultZapLogger`, `MergeOutputPaths`, `mergePaths`, `ConvertToZapFormat`; import `fmt` and `slices`.
**Why:** `flags` and `embed.Config.setupLogging` build etcd's logger with them, at every start of etcd's own main.
**Evidence:** Go's own code, translated and proved; with them `setupLogging` and etcd's flag parsing need no assumption about their logger.
**Limits:** they build on `zap.Config.Build`'s existing model, a listed known limitation. `mergePaths` also needs `slices.Compact`, which goose refuses; its spec stays a hypothesis of our proofs, not an axiom.

## 2. `os.IsNotExist`, `grpclog.NewLoggerV2`, `zap.ReplaceGlobals`
**Change:** `IsNotExist` in `Code/os.toml`; `NewLoggerV2` in `grpclog.toml` (import `io`); `NewLoggerV2` and `combineLoggers` in `grpclog/internal.toml` (imports `io`, `log`); `_globalMu` and `ReplaceGlobals` in `zap.toml`.
**Why:** etcd's main calls them: to look for its data directory, and to set the global loggers.
**Evidence:** Go's own code, translated and proved with no axiom of this repository.
**Look at this:** zap's package fact is hand-written and grows by one clause: `_globalMu` guards `_globalL` and `_globalS`. The initializer's proof establishes it.
**Limit:** `io.MultiWriter` has no body in Perennial, so its spec stays a hypothesis of our proofs. We have a proof over its real body, to propose to Perennial.

## 3. `net.ParseIP`, `net/netip`, and the model of `unique`
**Change:** `net.ParseIP` and the `netip` functions it needs get their bodies, in place of two opaque ones (`netip.ParseAddr`, `Addr.Is4`), which go. `netip`'s variables `z4` and `z6noz` are initialized instead of skipped. `unique` is translated from **our model, hand-written trusted code** (`models/unique/handle.go`, 20 lines of code).
**Why:** `embed.Config.Validate` calls `net.ParseIP` on each listen address.
**Why a model:** Go's `unique` uses weak pointers and the runtime's hash tables, which the semantics lacks. The model is one mutex-protected map from a value, boxed with its type, to a permanent pointer.
**Evidence:** an independent reviewer compared the model with Go 1.27.3 by running programs: 79 transcript lines, 13 panics, 400,000 random pairs, concurrency with `-race`, and Go's own `netip` and `url` tests, all equal. The netip functions are translated from Go's own source.
**Limits:** it is claimed only for types like `netip`'s `addrDetail`, the one type a verified program uses it at. For others there are five visible differences, tabled in `notes/axiom-review/unique-model.md`; any new user of `unique` must be checked against that table. An earlier version of the model was wrong (it confused `Make[any](1)` with `Make[int](1)`); our tests found it. The review found the tests too weak, so we extended them: they now catch all 15 broken versions the reviewer tried.
**Also:** `net` now initializes `netip` first, so some packages start in another order. We found nothing that depends on it, by reading only.

## 4. Initializers of `encoding/csv`, `mime/quotedprintable`, `grpc/internal/buffer`
**Change:** three new configuration files that translate the packages' variables only (error values and four small constants), and an import line in each importer (`pflag`, `mime/multipart`, `grpcsync`). Three lines leave `etc/omitted-inits.txt`, whose own check passes.
**Why:** the rule that every initializer goose can translate is translated.
**Evidence:** proved by the generated initializer proofs, no axiom. The whole gates script fails only on the 65 rows and the 28 collections that contain them.
**Limits:** none known; no verified code calls these packages.

## Files
Beside this file, for each part N: the exact configuration text (`N-*.diff`), the old and new fingerprints (`N-*.rows`) and the names that are new in the statements (`N-names.txt`). `thirty.md`: the 30 omitted initializers with no accepted reason.
