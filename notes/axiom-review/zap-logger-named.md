# `zap.Logger.Named.wp_proof` (#85 A11, 2026-12-10)

Review by the `axiom` skill's question (coordinator-E #85 7589287168, option (ii)): does any Go program that calls
`Named` on a logger meeting `zapLoggerOk` panic while `zap.Logger.Named.spec` proves it safe? Author's review
(etcd-grove-d4, #85 lead); reading only, no Lean or Go run. Goes into the next Frans packet as a new axiom.

**The axiom.** `axiom zap.Logger.Named.wp_proof : zap.Logger.Named.spec` (`Proof/go_uber_org/zap/Logger__Named.lean`),
the server `Link`'s pending hypothesis `h_zap_Logger__Named` until then, same statement:
pre `isPkgInit zap ∗ zapLoggerOk l`, post `∃ l', RET #l'; zapLoggerOk l'`.

**Go** (zap v1.28.0, `logger.go:154-165`, `:317-320`):
```go
func (log *Logger) Named(s string) *Logger {
	if s == "" { return log }
	l := log.clone()
	if log.name == "" { l.name = s } else { l.name = strings.Join([]string{l.name, s}, ".") }
	return l
}
func (log *Logger) clone() *Logger { clone := *log; return &clone }
```

**Attacks.**
1. *Nil receiver.* `Named(nil, "x")` panics at `*log`. Excluded: `zapLoggerOk l` holds `↦□` of `l`'s fields, so
   `l ≠ nil`. (`Named(nil, "")` returns `nil` without panicking, and the post's `zapLoggerOk nil` is then false, but the
   premise already excludes `nil`.)
2. *A zero `&zap.Logger{}`.* `Named` itself does not use the core, so it does not panic. `zapLoggerOk` excludes a zero
   logger anyway (it names the nop core: `notes/axiom-review/zap-zero.md`).
3. *The post at `s = ""`.* `l' = l`, and `zapLoggerOk l` is persistent. True.
4. *The post at `s ≠ ""`.* `l'` is a fresh struct whose fields equal `l`'s except `name`. `zapLoggerOk` constrains `core`,
   `development`, `addCaller`, `onPanic`, `onFatal`, `clock` (all copied) and `name` (`↦□` of some string; the new
   name is a fresh string). The three unconstrained fields are copied as they are. A caller can't use them to
   panic later through a spec, because every zap spec takes only `zapLoggerOk`. True.
5. *Concurrency.* zap never writes a `Logger` after construction (every option clones), so concurrent `Named` calls
   race only on reads. True of the persistent `↦□`.
6. *`strings.Join`.* The name lengths here are etcd's constants (`"raft"`), so no overflow. Join's allocation of
   `len(name)+1+len(s)` bytes can't exceed memory for names produced by finitely many `Named` calls of constant strings.
   etcd calls `Named` only in `raftConfig` (`cfg.Logger.Named("raft")`).

**Verdict: survives.** No program meeting the precondition panics in `Named`, and the post holds of the returned
pointer.

**Retirement path (i).** `zap.nopLogger` gains `↦□` of `errorOutput`, `addStack` and `callerSkip` (`NewNop` owns the
whole struct). Then `clone`'s whole-struct load is provable, `Named` is translated (`zap.toml`) and proved over it.
This waits on the per-axiom polarity walk over the axioms of the 10 files that mention `zapLoggerOk` (#85 7589228101).

**Correction (2026-12-10, bdZap; #85 route (i)).** Attack 6's verdict was wrong. It argued from etcd's callers, which pass the
constants `"raft"` and `"bbolt"`, but `zap.Logger.Named.spec` restricts neither `s` nor the logger's name (`zap.nopLogger`:
`∃ n : GoString`). On a named logger, `Named` calls `strings.Join([]string{name, s}, ".")`. Go's `Join` panics on output-length
overflow (`strings/strings.go:487-499`), and Perennial's proved `strings.Join.spec` requires the result to be shorter than `2^61`.
So the spec claims safety for unbounded `name` and `s`, which the model cannot prove.
- No real Go program reaches that panic, because two strings in memory cannot add up to `2^61` bytes.
- So the axiom is not refuted by a Go program. But it claims more than the model proves, and it is unprovable as stated.
- Retirement needs a statement change: the options are on #85.
- **Lesson (E #85 7597205354).** Argue each of a review's attacks from the spec's own quantifiers, not from the callers. Here the
  arguments `"raft"`/`"bbolt"` are what etcd passes. They are not what the spec admits: it is quantified over every `s`, and over
  every `zapLoggerOk` logger, whatever its name.
