# pinC zap: the closure rows of zap's stack annotation and `multierr.Append` (etcd-grove#94, 2026-12-16)

The 11 axioms of this group (`EtcdServer.leaseTimeToLive.implOk`, `EtcdServer.rangeStream.implOk`,
`storage.NewBackendQuota.wp_proof`, `bootstrap.wp_proofOne/Restart/Unserved/wp_proof_dist`,
`etcd_dist.Watch_dist/RequestProgress_dist/Serve_dist`, `etcd_dist.authd.WatchOn_dist`) each take a class
(through the import closure of their package's `Assumptions`) that pins `*zap.Logger.check` and
`*zapcore.CheckedEntry.Write` to their translated bodies. Those bodies called ten names-only entries, the
110 `closure` rows (10 keys x 11 axioms). Every key is now **translated with its real body**; no trusted
opaque, no model, no names-only change, no spec change, no class added to any binder (the classes come
through the import lists: `buffer` now imports `strconv`, `stacktrace` imports `buffer` and `pool`,
`multierr` imports `sync/atomic`).

Sources: zap v1.28.0 and multierr v1.11.0 (the etcd fork's `server/go.mod`: `go.uber.org/zap v1.28.0`,
`go.uber.org/multierr v1.11.0 // indirect`).

## Per key

| key | outcome | Go | its callees (the new frontier) |
|---|---|---|---|
| `*buffer.Buffer.Free` | translated | zap buffer/buffer.go:144 | `Pool.put` (translated, pool.go:51) -> `pool.Pool.Put` (already translated) |
| `*buffer.Buffer.String` | translated | buffer/buffer.go:98 | none (`string(b.bs)`) |
| `stacktrace.Capture` | translated | internal/stacktrace/stack.go:71 | `_stackPool` (variable, now translated), `pool.Pool.Get` (translated), Perennial's `runtime.Callers` (translated over the trusted `callers`) and `runtime.CallersFrames` (translated) |
| `stacktrace.NewFormatter` | translated | stack.go:154 | none |
| `*stacktrace.Stack.Count` | translated | stack.go:121 | none |
| `*stacktrace.Stack.Free` | translated | stack.go:113 | `pool.Pool.Put` |
| `*stacktrace.Stack.Next` | translated | stack.go:127 | Perennial's `runtime.Frames.Next` (its Go model, `goose/model/overlay/runtime/symtab.go`) |
| `*stacktrace.Formatter.FormatStack` | translated | stack.go:160 | `Stack.Next`, `Formatter.FormatFrame` |
| `*stacktrace.Formatter.FormatFrame` | translated | stack.go:170 | `Buffer.AppendByte`/`AppendString`/`AppendInt` (translated, buffer.go:41, :51, :56) -> `strconv.AppendInt` (**Perennial**, below) |
| `multierr.Append` | translated | multierr error.go:435 | `fromSlice` (error.go:339), `inspect` (error.go:315), both translated; `atomic.Bool.Swap` (Perennial, translated) |

Also translated, though no row named them: `buffer.Pool.Get` (pool.go:44, the method value
`bufferpool.Get` holds) and `Buffer.Reset` (buffer.go:104), so that the pool's whole path is real code.

`stacktrace._stackPool` (stack.go:33) was a skipped variable (`[[skip]]` in `stacktrace.toml`): `Capture`
and `Stack.Free` read it, and goose refuses a reference to a skipped variable, so it is now translated with
its initializer (`pool.New` of a function literal; `etc/gen-init.py` `SPECIAL['go_uber_org.zap.internal.stacktrace']`,
proved over `zap.internal.pool.New.wp_proof`; the package's `wp_initialize'` moves to `InitLinked.lean`). One
skip fewer.

## Perennial

`strconv.AppendInt` (go1.26.11 `strconv/number.go:220`, `return strconv.AppendInt(dst, i, base)` over
`internal/strconv`'s, already translated) was names only in Perennial. Translated, with `AppendUint`
(number.go:226), on the Perennial branch `pinC-zap-strconv-appendint` (`f802639c9`, off the pin `8cc0b761b`,
clone `/shared/tmp/ps2/pinC/zap/pkgs/perennial`): a toml line and the regenerated `Perennial/Code/strconv.lean`.
Translation only (no trusted change). It needs a pin bump; until then `strconv.AppendInt` would be a new
`closure` row (via `*buffer.Buffer.AppendInt`).

## Trusted changes

None.

## Other files the change moves

- `etc/gen-init.py`: `SPECIAL['go_uber_org.zap.internal.stacktrace']` (the `_stackPool` initializer), multierr's doc
  (it now initializes `sync/atomic`); regenerated `Init`/`InitLinked`/`PkgTable` files.
- `Proof/go_uber_org/zap/PkgInit.lean`: `buffer`'s instances moved before `stacktrace`'s (now its import);
  imports of `Perennial.Proof.strconv.Base` and `Perennial.Proof.sync.atomic.Base`.
- `SpecPlan/Spec/PkgInit/` regenerated (`etc/gen-specs-pkginit.py`).
- `etc/tcb-report.py --check`: **CHANGED meaning of `zap.Stack.implOk`** (fingerprint 3764663076461876240 ->
  15027917478265373791): it takes `zap.Assumptions`, whose content now has the unfold lemmas of the newly
  translated `stacktrace`/`buffer`/`strconv` functions. Statement unchanged; the baseline needs `--check --update`.

## Last full run (VM, worktree at Perennial `f802639c9`)

Build completed (78401 jobs); tcb: only the `zap.Stack.implOk` fingerprint above; pin-check: 0 new findings,
the 110 rows of this group stale (cleared).
