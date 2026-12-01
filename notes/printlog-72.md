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

## Stage 1 (done, untrusted)

`Spec/fmt/Appendf.lean`, `Spec/fmt/Appendln.lean` and their proofs (`Proof/fmt/`), linked as
`fmt.wp_Appendf`/`fmt.wp_Appendln` (`etc/link-lean-first-fmt.txt`); `#print axioms`: Lean's three.
`Appendf` is exact on the verified subset (`fmt.Fits`/`fmt.isArg`, Perennial's real `doPrintf`).
`Appendln` takes `printArgOk R` operands and leaves its output unspecified: Perennial's `doPrintln`
(and `doPrint`) are Go models that append arbitrary strings.

**Decision (2026-12-01): the driver keeps its exact `Sprint`/`Sprintln`/`Println`/`Print` checks.**
They need real `doPrint`/`doPrintln` (a Perennial change, after the pin queue #9). `doPrint` was a model
because Go tells strings by `reflect.TypeOf(arg).Kind()`, provable now (reflectExt, Perennial PR 717);
`doPrintln` uses no reflection. Real versions are exact for the `fmt.Arg` subset, which is all the
driver passes. But the existing `Fprint`/`Fprintln`/`log.Println` callers admit `ArgsWf` operands
(named integer types, floats), which real `printArg` sends to `printValue` (reflection `Value.Int`,
strconv float formatting): those need #40's later stages first. Alternatives rejected: weakening the
driver to "some line" (the driver is the spec); a model of `Sprint` with exact output (a trusted model
of what is real Go). craq's `LogAx` stays until `printValue` covers struct fields (#40 S2).

## Stage 2 proposal (trusted: for Upamanyu's review, not implemented)

P1. **Standard streams at boot** (`GooseLang/Ext/Fs/Impl.lean`, `FsInit`). Instead of
`st.proc = ProcState.empty`: the process holds fd 1 and fd 2, write-only (`OsFd` with
`readable := false, writable := true`), on two distinct regular files of the roots' trees, recorded
in a new `FsState.stdio : Option (Ino × Ino)`. Environment: the supervisor creates both files empty
and syncs before the first start (so `FsInit` keeps "all on disk", the files being `ofDisk _ 0`), and
starts the program as `prog >out 2>err` (the truncation of an empty file changes nothing).
P2. **Restarts** (`MachineCrash`). The new process holds the same fds on the same two files, each
what the crash left (`CrashFile`), then truncated to 0 by the shell's `>` and not yet synced (the
truncate landed, `OsFile.land` of an `OsChange.ofResize _ _ 0 true`, so a later crash may leave
the old size or 0).
P3. **The stdio files stay put.** A step that would remove, rename (from or onto), truncate or open for
writing one of the two files is stuck (misuse is stuck, as for a forged fd). Reading them is allowed
(the driver reads `errors.log`).
P4. **`os.Stdout`/`os.Stderr`** (`models/os`, `TrustedCode/os.lean`). A Go model `NewFile(fd, name)`
(`&File{&file{name, pfd{Sysfd: fd, IsStream, ZeroReadIsEOF}, stdoutOrErr: true, off: 0}}`), and
`Stdout = NewFile(1, "/dev/stdout")`, `Stderr = NewFile(2, "/dev/stderr")` translated; the trusted
`Stdout.init`/`Stderr.init` go. `off = 0` is P1/P2's offset.
P5. **Go's write lock** (`models/os` `(*File).Write`). A `MODEL` field `wmu sync.Mutex` held for the
whole `Write`, as `poll.FD.Write` holds `fdmu`'s write lock: several loggers share `os.Stderr`.
(`WriteAt` takes none, as `poll.FD.Pwrite` takes none.)
P6. **Write errors.** The driver's theorem takes `NoIoErr S` (approved 2026-11-15 for the WAL,
`GooseLang/Ext/Fs/Premises.lean`) with `S` the two stdio files: no write to them fails, so the
os model's offset never becomes `-1` (after which every later `Write` is stuck, where Go keeps
logging). Alternative: on a failed `Write` keep the offset unknown instead of stuck (changes `os`'s
model for every file).

Not proposed: `2>&1` (one description, one offset; the model keeps an offset per `*File`), `>>`
(`O_APPEND` ignores `pwrite`'s offset), fd 0.

## Stage 3 prerequisite (found 2026-12-01): `time`'s calendar and the local zone

`log`'s `output` calls `formatHeader(buf, time.Now(), ...)`, which with the standard logger's
`LstdFlags` calls `t.Date()` and `t.Clock()` (`Lmicroseconds`: `t.Nanosecond()`). Perennial's
`time.toml` translates none of them. They run `t.locabs()`, which looks up the Location: for `Local`
(the default without `LUTC`), `localLoc` is initialized once by `initLocal` (`TZ`, `/etc/localtime`,
zoneinfo files read through `syscall`). So `log.Printf` through any logger with a date or time flag
needs, in Perennial:
- `Time.Date`, `Time.Clock`, `Time.Nanosecond`, `Time.UTC` (already), and their `abs*` helpers,
  translated (plain arithmetic);
- a Go model of the local zone: `initLocal` (or `Location.lookup` for `Local`) giving an arbitrary
  offset. A model fixing `Local` to UTC removes behaviours (a program could panic unless the hour is
  UTC's), so it would be unsound. Trusted: for Upamanyu's review, with stage 2.
Without it, stage 3 can prove only loggers whose flags have neither `Ldate` nor `Ltime` (`New` with
flags 0 or `Lmsgprefix`, the setters, `Output`, `Panic*` on such a logger): not `log.std`, not raft's
`DefaultLogger` (`log.LstdFlags`).

## Decisions on the stage 2 proposal (Upamanyu, 2026-12-01, in chat)

- **Approved:** P1 (fd 1/fd 2 at boot), P2 (restarts), P4 (`NewFile` model of `os.Stdout`/`os.Stderr`),
  and stage 3's prerequisite (time's `Date`/`Clock`/`Nanosecond` translated; the local zone a model
  with an arbitrary offset).
- **Questions, pending:** P3 (why the stdio files must stay put), P5 (why the os model had no write
  lock), P6 (what `NoIoErr` is).

## Scope (Upamanyu, 2026-12-01)

**No Go models for the parts of fmt's printing that our programs use, and log fully verified** (refined
the same day: what the driver and the verified systems reach, not all of fmt). Scanning (`Sscan*`, `Fscan*`, `Scan*`) is
out of scope. The fmt and log proofs live in etcd-grove, and fmt and log are translated there (lean roots
`fmt=` and `log=`, as `os=`), so `Printf`/`Println`/`Print` are real `Fprintf(os.Stdout, ...)`.
Unused corners (e.g. `%T`, `%p`, complex numbers, chans/funcs) may stay untranslated (stuck). First
step: survey the verbs and operand kinds that reach fmt from the driver and the verified systems; it
decides how much of items 1 and 2 is needed. The pieces:
1. `printValue` (the used kinds) translated and proved: may need reflection beyond today's (value reads at a kind,
   `Value.Field`/`Type.Field(i).Name`, map iteration and `fmtsort`, `Len`/`Index`, `Type.String`,
   `Value.Pointer`/`UnsafePointer`): coordinate with #40, which holds the reflection plan.
2. Float formatting: `strconv.AppendFloat` (`fmtFloat`, `fmtComplex`).
3. fmt translated in etcd-grove: port Perennial's 54 `Proof/fmt` files; re-point the code and proofs
   that use Perennial's fmt.
4. Drop the models (`Fprintf`, `errorf`, `doPrint`, `doPrintln`, the model printer, `underlyingAs`/
   `kindIs`, the trusted `Printf`) and re-prove the callers' specs over the real code.

## The survey (2026-12-01): what the verified programs pass to fmt and log

Every proof that applies a fmt/log printing spec, classified by operand (method and raw lists:
`/home/ubuntu/.claude-D/jobs/bb0086f5/tmp/survey/` on the worker machine, `calls.jsonl`,
`cands.txt`, `reach.txt`). Verbs reached: `%s %v %d %x %q %w`, widths `%016d %05d %016x`.

| operands | reached sites | real fmt needs |
|---|---|---|
| predeclared ints, strings, bools, `[]byte`, nil | ~380 | `printArg`'s type switch: the proved `fmt.Arg` subset |
| `Error()`/`String()` values (none with `Format`/`GoString`) | ~85 | `handleMethods`: proved |
| `%w` errors | ~20 | `errorf`'s wrapping: real Go, no reflection |
| named scalars without methods | **3**: bbolt `Tx.WriteTo` (`Pgid`, `%d`), hashicorp raft `raft.go:737`, `:999` (`ServerID`, `%s`/`%v`) | `printValue` Int/Uint/String: **reflection** |
| structs, `%+v`, `%#v` | craq only, behind the axioms `Craq/LogAx.lean` | `printValue` Struct/Pointer, type names: **reflection** |
| maps | k8s (2 axioms: labels, `sets.Set`), swift (`Println` over the no-op model) | `printValue` Map + `fmtsort`: **reflection** |
| floats, non-byte slices, `%T`, `%p`, complex | 0 | not needed |

Logging that is off never reaches fmt (dlog quiet, raft's abstract `isLogger`, vsr's `DiscardHandler`,
bbolt's zap/discard logger).

## Verdict: fmt with no models for the parts we use is not possible today

The 3 named-scalar sites need `printValue` at the Int/Uint/String kinds, which needs reflection
reads (`Value.Int`, `Uint`, `String`) that the reflection extension's Go models do not provide yet;
the axiom-backed composites (craq, k8s, swift) need struct fields, field names, type names and map
iteration (#40's deferred S2/S3). Everything else (about 485 sites) needs only real fmt over today's
reflection (`TypeOf`/`Kind` in `doPrint`, `ValueOf`/`Kind`/`IsNil` in `catchPanic`).

**Reflection targets** (`examples/specreq/reflect/fmtused.go`, in order of need; each a copy of
verified sites, checked against real fmt by `TestSnippets`, translated): `ReqFmtNamedScalar`
(blocks the 3 reached sites), `ReqFmtMap`, `ReqFmtStruct`, `ReqFmtGoSyntax` (retire the axioms).

## Progress and what remains

Done: the driver; `fmt.Appendf`/`Appendln` (Perennial's fmt); Go's `log` translated with its bodies
(project printlog, over etcd-grove's `os`); the reflection targets. On `printlog-72-os/2026-12-01`
(not building, WIP): P4 (`NewFile` model of `os.Stdout`/`os.Stderr`) and P5 (`Write`'s lock): they
change `os`'s package-init fact (the streams' `*File` cells and the lock's invariant) and every `File`
ownership predicate behind `Write` (`Proof/os/Off.lean`, `WriteLong`, `WriterStream`), and need fd 1/2
ownership at boot (P1), so they are stage 2 proper, to design as a whole.

Remaining, in order (none blocked on reflection but the last):
1. `log`'s specs: a `Logger` invariant (the atomics) and `outMu`'s lock invariant over a
   caller-chosen writer; then `log`'s package init (`etc/gen-init.py` SPECIAL entry: `std`), `New`,
   the setters, `Output`, `Print*`, `Panic*`, for flags without `Ldate|Ltime|Lmicroseconds`.
2. Perennial: time's `Date`/`Clock`/`Nanosecond` and the local-zone model (approved), then the pin.
3. Stage 2's `os` (P1, P2 with P3's open question, P4, P5, P6's choice): `std`, `fmt.Printf`/`Println`.
4. fmt translated in etcd-grove (a `fmt=` root, Go's code, no `[model]`); Perennial's `Proof/fmt`
   ported; `doPrint`/`doPrintln`/`errorf`/`Fprintf` proved as Go; callers re-proved.
5. After #40 provides `ReqFmtNamedScalar`'s reflection: `printValue` at those kinds; then the 3 sites.
