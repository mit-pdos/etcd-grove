<!-- Fresh axiom review (helper r8, 2026-12-03) of env80: goose_adequacy_start with the env hypothesis, syscall.envGet, the Getenv model, Crash.env. Its Go experiments stay in the reviewer scratch (/shared/tmp/zeldovich-proving-3/grpc/r8/). C1 is fixed by bee54be245. -->
# Review r8: `goose_adequacy_start` with `goose_env = σ.env` (env80, ff0b971b56)

Reviewer: r8 (grpc track, zeldovich-proving-3). Read-only; experiments under this directory.
Perennial pin `3d7ac3016`, Go `go1.27.3`.

## Verdict: SOUND WITH CAVEATS

The axiom stays sound and satisfiable. The Lean statements, the `GetEnv` step, the trusted
`envGet.impl` and the Go model `syscall.Getenv` match what real Go does. One problem is real, but it
is in the test harness, not in the logic: env80's `runEnv` snapshot undoes the drivers' own
`os.Unsetenv("ETCD_VERIFY")` (and the proxy variables). The harness therefore no longer sets up the
`ETCD_VERIFY` premise it says it sets up, and it never set up `GRPC_BINARY_LOG_FILTER`. This needs
fixing (C1 below). No theorem is refuted: a run whose environment breaks a premise falls outside the
theorem's statement.

## 1. Is the axiom still satisfiable? Yes.

The `Hwp` hypothesis gains `hG.goose_localGS.goose_env = σ.env`. That conjunct is word for word
what Perennial's *theorem* `goose_adequacy_below` (`Perennial/GooseLang/AdequacyAlong.lean:128`)
gives its WP proof. The rest of Perennial passes the same conjunct (`goose_adequacy_blang`, and the
state interpretation's `σ.env = L.goose_env`, `DistAdequacy.lean:93`). So the axiom still differs
from a proved theorem only in `startRights` and the `As`/`Ds` premises. Read with the rights as
`True`, it is `goose_adequacy_below`, so the header's satisfiability argument carries over
unchanged. `goose_adequacy_start_all` passes the new hypothesis through as well.

## 2. Can a program get contradictory facts about the environment? No.

- `goEnv` is a projection of the ghost `GooseLocalGS`, a plain `GoString → GoString`. No heap cell
  or persistent points-to is involved, so the cross-world pattern (LESSONS 2026-11-17) does not
  apply.
- No axiom of this repository mentions `goEnv`, `goose_env` or `envGet`. `grep '^axiom'` over
  `Proof`/`Spec` finds no env-related axiom, and `etc/tcb-baseline.txt` has none.
- The repository uses the environment in two ways:
  - **Premises, at the linking level:** the `hbinlog : goEnv "GRPC_BINARY_LOG_FILTER" = ""`
    hypotheses of the `InitLinked` modules, discharged from the statements' `σ.env` premises.
  - **Proved specs** (`syscall.envGet`, `syscall.Getenv`, `os.Getenv`), all returning
    `goEnv key`.

  Every fact is an equation about one fixed function, so it cannot contradict another.
- In the model, `runtime_envs` (and therefore `Environ`/`copyenv`) is `arbitraryStrings`, unrelated
  to `state.env`. That only adds behaviours: a proof cannot use the two being consistent, and it
  cannot derive a false fact from them being inconsistent.

## 3. Real `os.Getenv` against the model: they agree

`syscall.Getenv` at go1.27.3 (`src/syscall/env_unix.go`) works like this:
- `envs = runtime_envs()` is set at package init.
- `copyenv` is a `sync.OnceFunc`. It keeps the first entry of each key, blanks later duplicates, and
  ignores entries without `=`.
- The empty key gives `"", false`.

I tested it with `envsem/main.go`, which `ForkExec`s itself with a raw `envp` of
`A=1 A=2 B C= =z A=x=y D=a=b GRPC_BINARY_LOG_FILTER= GRPC_BINARY_LOG_FILTER=* ETCD_VERIFY=all`:

| key | result |
|---|---|
| `A` | `"1"` (first entry wins) |
| `B` | `""`, false (entry has no `=`) |
| `C` | `""`, true |
| `""` | `""`, false |
| `"A=x"` | `""`, false |
| `D` | `"a=b"` |
| `GRPC_BINARY_LOG_FILTER` | `""`, true (first entry wins, so the later `*` is ignored) |

These all match the `state.env` docstring (`Lang.lean:529`) and the model:
- **Value:** `envGet` gives the value of the first entry whose key matches.
- **`found`:** the model `Getenv` returns `found = true` for a non-empty value and lets the run
  choose it for `""`, which covers both of Go's answers.
- **Keys with NUL:** they can never match, because `envp` entries are C strings, so the value is
  `""` in both.
- **Real `os.Getenv`:** it differs only through `testlog`, whose logger is nil unless
  `-test.testlogfile` is given. That is the `isPkgInit` fact, and it also holds in the harness's
  child mode, which exits before `m.Run`.
- **The runtime:** `goenvs_unix` and `gogetenv` never write `envs`, and on Linux the runtime changes
  no variable. GODEBUG is read but not written.
- **cgo:** with `CGO_ENABLED=0` there is none. With cgo, a C `setenv` would not change Go's copy
  anyway.

## 4. Can any code reach an environment setter? Not in the verified programs.

**Translated code.** `os.Setenv`/`Unsetenv`/`Clearenv` and `syscall.Setenv`/`Unsetenv`/`Clearenv`/
`runtimeSetenv` exist only as name constants (`Code/os.lean:464`, `Code/syscall/chunk0.lean:4424`,
Perennial's `Code/os.lean:418`). There is no `.impl` anywhere, so a call is stuck. The one
translated caller is bbolt `internal/common`'s `EnableVerifications`/`DisableVerifications`
(`Code/go_etcd_io/bbolt/internal/common.lean`). Those are test helpers, and a WP proof would have to
show they are unreachable.

**Real binaries.** This covers the untranslated and axiomatized code too, since the linker drops
every function no code can call. I built with go1.27.3 and `CGO_ENABLED=0`, then ran `go tool nm`:
- **Plain builds:** `etcd/dist/cmd/{server,client,node}`, `etcd/dist/putget/cmd/{member,client}`,
  `etcd/dist/putgetk/cmd/member` and `lib/grpcdriver/cmd/{server,client}`. None of these links
  `os.Setenv`, `syscall.Setenv`, `syscall.Unsetenv` or `Clearenv`. The only env symbols are
  `os.Getenv`, `syscall.Getenv`, `runtime_envs`, `goenvs_unix` and `gogetenv`.
- **The deployed test binaries** (`etcd/dist`, `etcd/dist/putget`; `go test -c`) do link
  `os.Setenv`/`syscall.Setenv`/`Unsetenv`, through `testing`'s `T.Setenv` and the drivers'
  `TestMain` loop. In child mode none is reached: `TestMain` checks `*_PROC` and exits before the
  `Unsetenv` loop and before `m.Run`. This is the existing test-binary-prelude gap, not a new one.
- **Not checked:** the QuePaxa, hraft and kvnet binaries, and `k8s/dist` (not in this worktree's
  examples module).

## 5. Does the harness snapshot reach every start and restart? Yes, but it now breaks the drivers' premise setup.

**Reach.** `Machine.Start` (`proc.go:46`) and `RerunInUserns` both use `withRunEnv`. Every
`Run` start and restart (`run.go:153, 221, 368, 386`) goes through `startLogged → m.Start` with the
fixed `r.cmd.Env`, so each restart gets the same `envp` (with `os/exec`'s `dedupEnv` applied each
time). `ip netns exec` (iproute2 6.19) calls `getenv` but never `setenv`/`putenv`, so it passes the
environment through unchanged. `RerunAsRoot` (`sudo -n env …`) resets the environment, but the
rerun harness then takes its own snapshot, and every machine it starts sees that one. So
`Crash.env` holds.

**C1, the regression.** `runEnv = os.Environ()` is a package-level variable of `robust`, so it is
set during package initialization, before `TestMain`. The drivers `etcd/dist/dist_test.go:36`,
`putget/putget_test.go:42` and `putgetk/putgetk_test.go:52` call `os.Unsetenv("ETCD_VERIFY")` (and
the proxy variables) in `TestMain`, as their comments say, to "give [the machines] the one the
theorems' premises describe". Since `bdd6b41a87` that has no effect on the machines.

I reproduced it with `envsnap/snap_test.go`, which uses the real `robust` package through a
`replace` directive. Run as `ETCD_VERIFY=all GRPC_BINARY_LOG_FILTER='*' go test`, it prints:
```
parent after os.Unsetenv: ETCD_VERIFY=""
child ETCD_VERIFY="all" GRPC_BINARY_LOG_FILTER="*"
```
So a harness run from a shell with `ETCD_VERIFY` set runs members outside the premise `HEnv`.

The proxy unsets are lost the same way. The server refuses to start when a proxy is set
(`proxyEnvSet`), so that costs a failed run, not a wrong result. No driver has ever cleared
`GRPC_BINARY_LOG_FILTER` (the new `Hbinlog`), and `k8s/dist`'s `TestMain` clears nothing.

**Suggested fix.** Have the drivers add `"ETCD_VERIFY=", "GRPC_BINARY_LOG_FILTER="` (and empty
proxy variables) to `robust.Command.Env`. `dedupEnv` keeps the last entry, so the child sees `""`.
Alternatives: have `robust` remove these keys from `runEnv`, or take the snapshot at the first
`Start`/`NewRun` instead of at package init.

## 6. The new statement premises

- `σ.env "ETCD_VERIFY" = ""` and `σ.env "GRPC_BINARY_LOG_FILTER" = ""` are plain conditions on each
  machine's launch environment, which can be met. They replace the opaque `EtcdVerifyOff` with
  something more checkable.
- In the dist statements, `HEnv` covers the members only (`σs`) and `Hbinlog` covers all machines.
  That fits if clients never read `ETCD_VERIFY`. I did not check that the client programs never
  reach `verify.getEnvVerify`; worth one grep by the author.
- `Crash.env` is needed for the crash statements, where the premise is stated on the initial `σ` of
  each machine. The harness satisfies it, as shown in section 5.

## 7. Docstring nits (not soundness)

- "Go's runtime copies envp once at start" is accurate only in part. The runtime builds `envs` at
  start, and `syscall` copies it at package init and indexes it once (`copyenv`). The conclusion is
  the same.
- "which the harness makes hold by construction: it reads its own environment once per run" is true
  for `Crash.env`. It should not be read as the harness establishing the premises themselves (C1).

## Not tried

- QuePaxa, hraft and kvnet real binaries (symbol check).
- A Lean counterexample: there was no gap to build one from, and Lean is not allowed on this host.
