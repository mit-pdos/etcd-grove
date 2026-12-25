# Request: a check that no proof reaches the standard logger's writer

Status: proposal, not approved. Branch `p2-su-errlog/2026-12-24`, commit `c684ef8aaf3`, over `p2-su-serve-fix`. Not pushed. No trusted change, no proof change.

## Why
`ServerServe_implOk` allows a server with a nil `ErrorLog`. That server logs through `log.Printf`. If the program gave the standard logger a writer that panics, the process ends. No proof can run such a program today. The check fails when that may have changed.

## What
- `etc/stdlog-check.py`, `etc/StdLogCheck.lean`: the check.
- `etc/stdlog-routes/`: a Go program that finds the routes in the sources, and its list `routes.txt`.
- `etc/stdlog-pins.txt`: the text of what exists today.
- `etc/stdlog-tests/StdLogTests.lean`: the controls.
- `etc/gates.sh`: one line, after `response-readfrom-check.py`. 20 s on the VM.

It reads every constant of the 32 root environments: its type, and its value unless it is a theorem. It fails on:
1. a mention of a route, of `log.std`, of `os.Stderr`, of a `log.Logger`'s memory, or of `(*log.Logger).SetOutput`;
2. a body or an initializer of one of these names;
3. a change of a pinned text.

Names by themselves are no finding. A call in a translated body is no finding either: it is stuck until something is said of the callee.

The failure message says the fix: `ServerServe_implOk` must ask that a nil `ErrorLog` comes with a standard logger whose writer does not panic.

## Routes
`log.std`, `log.SetOutput`, `log.Default`, `log.Writer`, `log/slog.SetDefault`, `(*log.Logger).SetOutput`; zap's `RedirectStdLog`, `RedirectStdLogAt`, `redirectStdLogAt`; klog's `CopyStandardLogTo`; containerd/log's `SetFormat`; k8s component-base's `InitLogs`, `ValidateAndApply` and their callers (36 function and variable names in all, with `os.Stderr` 37).
`os.Stderr` is there because `*os.Stderr = os.File{}` breaks the writer without touching the logger.
`SetFlags` and `SetPrefix` are no routes: they cannot make a write panic. A spec that gives the logger's memory for them is caught by the memory.

## What exists today, and why it is harmless
The requirement "fails if any of these has a translation, a model or a spec" would fail today. These items are pinned by their full text instead.
- Perennial's `Code/log.toml` and `TrustedCode/log.lean`: `std` is not allocated; `Default` is `opaque`; `Printf`, `Println` and `init.0` do nothing.
- `log`'s package fact is `True`. Its initializer gives nothing else.
- `ownLogger l` comes only from `log.New`, for a logger it allocates. The three setters ask for it and give it back.
- `Printf`'s and `Println`'s specs give no memory.
- raft's and bbolt's `DefaultLogger` promote `SetOutput` to their embedded logger. That logger is `log.New`'s. No statement gives its memory.
- go-craq's axioms say that `log.Default()` satisfies the opaque `StdLogger`. It has no law, and gives no memory. A new axiom or definition that mentions `StdLogger` is a finding.
- `os.Stderr`: the variable is known, read-only. Nothing is said of the `File`.
All these reasons were checked and hold.

## Controls
184: three for each of the 37 names (a table entry, an axiom, a body), 19 for the other mentions, two for each of the 23 pins (changed, gone), 4 that must pass, 4 stated limits. All as expected.

## Runs
| Tree | Result |
|---|---|
| this branch | ok |
| `lean` (`f080e8b0796`) | fails, only because `httpSrvCfgOk` is not there yet |
| p2-su-close (`660516580d6`, its commit, not its uncommitted edits) | the same |

`httpSrvCfgOk` comes with the Serve repair. The check must land with it, not before.

## Not seen
- What an opaque predicate means, `StdLogger` apart.
- A claim about every variable (`∀ v, ⊢ globalAddr v ↦ ..`), or a name joined from pieces.
- An axiom on another function whose Go code reaches a route without saying so. The list follows static calls only, not interfaces or function values. One platform, no build tags, no test files.
- 66 of the 5563 packages scanned had type errors. The 40 of them met in go-src, third_party and the main examples module were also searched as text: nothing. The rest were not.
- A module that no root imports.
- A new Go version or a new module pin can add a route. Run `etc/stdlog-check.py --routes DIR...` then. It is not in the gate: it takes minutes.

## The docstring
`docstring-stdlog.patch` replaces "no check watches this one". It applies after `/shared/tmp/ps2/p2-su-serve-fix/docstring-coverage.patch`; tried in that order. Not committed.

## What could go wrong
A Perennial change to `log`, even to a docstring, makes the check fail until someone reads it and runs `--write-pins`. That is intended.
