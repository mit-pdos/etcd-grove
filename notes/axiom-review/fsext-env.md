# The process environment in the Linux file extension (#80)

Fresh `axiom` review, 2026-12-04, of the trusted text branch `issue80-env-fsext` adds for the
environment (after Upamanyu's ruling moving it out of Perennial's core, Perennial `e50b44ef2`):

- `GooseLang/Ext/Fs/Impl.lean`: `OsState.env` (field and docstring); `GetenvStep` (returns
  `#(st.env k)` for `v = #k`, heap and state unchanged) as `FsStep`'s third disjunct; `MachineCrash`'s
  last conjunct `st'.env = st.env` (so `OsCrash` and every crash relation built on it, `fsSemWith Q`,
  `fsSemWithS SQ Q`, `etcdFsSem`); the header's "Restarts" sentence; `FsInit` unchanged (no condition on
  `env`).
- `TrustedCode/syscall.lean`: `envGet.impl := λ: "key", ExternalOp Fs.fsExt.name "Getenv" "key"`, under
  `syscall.Getenv`'s Go model (`models/syscall/model.go`: `envGet(key)`, `found` chosen for `""`) and
  `os.Getenv`'s translated body (`testlog.Getenv`, then `syscall.Getenv`).

**Verdict: survives.** No Go program found that panics, or reads a value the model excludes, while a
no-panic triple is provable from these rules.

## Claims and attacks

1. *Each read returns the launch environment's value* (the docstring's rule: first `k=` entry, `""`
   for no entry, the empty key, keys containing `=`). Attack: an `envp` whose real `Getenv` value
   differs from the docstring's (duplicates, `K=`, `=K`, entries without `=`, empty entries, keys with
   `=`, 100 random environments). Go: `examples/osfs/semantics/env_getenv_test.go` re-execs itself
   with each `envp` (`syscall.ForkExec`, unmodified) and compares `os.Getenv`/`syscall.Getenv` with the
   rule over `/proc/self/environ`: **PASS on configuration C** (VM, Linux 7.0.0-1018-gcp, `check.sh`
   passed, go1.27.3, `run-models-on-c.sh -run TestGetenv`). In any case the semantics allows *every*
   function: a theorem is over all of them, so even a wrong docstring would not make a triple
   provable for a real run (the docstring is the bridge only for a statement's premise, which names
   keys etcd and gRPC read, of ordinary form).
2. *No step changes the environment; two reads of a key agree.* Attack: change it mid-run.
   `os.Setenv`/`Unsetenv`/`Clearenv` and `syscall`'s are names-only (no `FuncUnfold`: `Code/os.lean`,
   `Code/syscall/chunk0.lean`), so a program reaching one is stuck, no WP; the runtime changes `envs`
   only through those (`runtime.syscall_setenv_c`, cgo; no cgo here); `internal/godebug` updates its own
   table, not `envs`. The test reads every key twice. Blocked.
3. *`found`*: the model chooses it for `""` (Go: true for `K=`, false for no entry) and says true for a
   non-empty value: both of Go's answers kept. Blocked.
4. *A restart keeps the environment* (deployment assumption, `env_restart_env.go`). Not refutable by a
   program (the kernel gives a new process its parent's `execve` argument); evidence: the robustness
   harness passes the same `r.cmd.Env` to every start (`examples/lib/robust/run.go:153`) and never
   calls `Setenv` (grep). A deployment that relaunches with another environment is outside every
   theorem, as the header says.
5. *`GetenvStep` touches nothing* (`h' = h`, `st' = st`): the step makes no system call (Go reads its
   copy of `envp`); no fd, mapping or heap cell is involved, so no `HeapRendered` is owed. A
   non-string argument (`v` not `#k`) is stuck. Blocked.
6. *Ghost side* (untrusted, but checked for an inconsistency that would make a false triple
   provable): `osLocalCtx` holds `⌜hL.env = st.env⌝`, preserved by every step (`isFsStep_env`,
   `fsStep_env`, proved) and every crash (`machineCrash_env`, `osLocalCrashStart`); `fsEnv_indep`
   (every registration of the extension gives one environment) is proved from `HasExt.sem_eq` and
   proof irrelevance. No law, axiom or opaque added.
7. *Cross-world* (the `crossWorld` check): `EnvAll`/`EtcdVerifyOff` are statements about the
   generation's `OsGS.env`, a value fixed by the extension's ghost state, not about heap cells; no pure
   conclusion about an opaque function of a pointer. Not applicable.

Not tried: an `envp` larger than the kernel's `ARG_MAX` (no process starts); the GODEBUG reads
(`crypto.fips140.godebugFips140`, opaque, unchanged by this branch).
