# printlog (#72): a printing and logging driver, and real `log`/`fmt` print proofs

Low priority (Upamanyu, 2026-12-01): only when nothing helps the main distributed-systems proofs.
Branch `printlog-72/2026-12-01`. Claim: #72 (comment 7296979070).

## The driver (`examples/printlog`)

`Main(dir)` runs in a process whose fd 1 and fd 2 are `dir/out.log` and `dir/errors.log`, opened as
by `>dir/out.log 2>dir/errors.log`. Go test `TestMainRuns` (50 runs, `-race`) starts it as a child
process in exactly that environment and checks every section's output reaches its file.

| Section | Property | Real callers relying on it (translated call sites) |
|---|---|---|
| `sprintSection` | `Sprintf`/`Sprint`/`Sprintln` output: ints, strings, bools, `[]byte`, Stringers, `%x %05d %%` | `fmt.Sprintf` ×378, `fmt.Sprint` ×40, `fmt.Sprintln` ×6 (etcd, raft, k8s, kits) |
| `errorfSection` | `Errorf`'s message; `%w` wraps (`Is`, `As`, `Unwrap`); `%v` of an error does not | `fmt.Errorf` ×607 |
| `fprintSection` | `Fprintf`/`Fprint`/`Fprintln`: one `Write` of the formatted bytes, its result returned | `fmt.Fprintf` ×71, `fmt.Fprint` ×14 |
| `appendSection` | `Appendf`/`Appendln` | `log`'s own `output` (`Printf`, `Println`) |
| `stdoutSection` | `fmt.Printf`/`Println`, `os.Stdout.Write`: a successful write wrote everything | `fmt.Printf` ×12 (etcd cache, client-go, swiftpaxos, rabia, raxos), `fmt.Println` ×6 (rabia tcp, raxos) |
| `stderrSection` | `Fprintln(os.Stderr, …)`, `os.Stderr.Write` | bbolt `dump`, pflag `Usage` |
| `methodsSection` | formatting runs operands' `String` once per directive/operand, in `log.Printf`/`Println` too | the #56/#71 gap |
| `loggerSection` | `log.New` Logger: one `Write` per line, prefix, newline; `Output`, `Print*`; `SetFlags`/`SetPrefix`/`SetOutput`, `Flags`/`Prefix`/`Writer`; `Lmsgprefix`; a header with `LstdFlags|Lmicroseconds|LUTC|Lshortfile` | `log.New` ×5 (raft `DefaultLogger`, bbolt, swiftpaxos `dlog`); `Logger.Printf` ×32, `Println` ×16, and raft/bbolt wrappers' `Output`/`Set*`/`Panic*` |
| `stdLoggerSection` | `log.Default()` is the standard logger on `os.Stderr`; package-level `Printf`/`Println`/`Print`/`SetOutput`/`SetFlags`/`SetPrefix`/`Flags`/`Prefix` use it | `log.Default` (craq), `log.Printf` ×60, `log.Println` ×31 |
| `panicSection` | `Panicf`/`Panic`/`Panicln` (package and Logger) log, then panic with the message string | `log.Panicf` ×5 (etcd `wait`, paxos), `log.Panic` ×2 |
| `concurrentSection` | one Logger from several goroutines: each line whole, one `Write`; std, another Logger on `os.Stderr` and `Fprintf(os.Stderr)` at once | raft's default logger beside `log.std`; every kit's concurrent logging |
| `stderrFileSection` | the stderr file ends with the last line written to `os.Stderr` | (the boot assumption, observed) |

Not exercised: `log.Fatal`/`Fatalf`/`Fatalln` (×11 in swiftpaxos, gryff, raxos): they exit, a safe run
under `Robust`, so a driver must not rely on them (`etc/exit-check.py`).

## Decisions

- **fd 1 and fd 2, distinct files** (2026-12-01, Upamanyu raised fd 1). Both standard streams get the
  boot assumption: `>out.log 2>errors.log`, write-only, offset 0, no `O_APPEND`, two distinct files in a
  root. Not `2>&1`: the two fds would share one open file description (one kernel offset), and the os
  model keeps an offset per `*File`. Not `>>`: the model's `Write` is `WriteAt` at its offset, and an
  `O_APPEND` fd ignores the offset. fd 0 is not needed (nothing reads stdin).
- **Stages** (claim comment): 1 untrusted (driver, `fmt.Appendf`/`Appendln` specs); 2 trusted, for
  Upamanyu's review (the boot assumption in `FsInit`/`OsCrash`, real `os.Stdout`/`os.Stderr` `*File`s, the
  per-`File` write lock in `models/os` `Write`, write errors: `NoIoErr` on the two files, or an unknown
  offset instead of stuck); 3 translate `log` in etcd-grove (a `log=` lean root, as `os`); 4 the driver's
  theorem, then the dependents (craq `LogAx`, rabia, net/rpc, QuePaxa `fmt.Println`, `log.NewModel`).
- **`fmt.Println`/`Print`/`Printf`**: Perennial's `fmt.toml` excludes them (they need `os.Stdout`) and
  trusts `Printf`. With etcd-grove's `os` they translate as Go (`Fprintln(os.Stdout, a...)`), which needs
  `fmt` to see etcd-grove's `os`: decide in stage 3 whether etcd-grove translates them (a Go model
  overlay) or Perennial's `fmt` gains them.
