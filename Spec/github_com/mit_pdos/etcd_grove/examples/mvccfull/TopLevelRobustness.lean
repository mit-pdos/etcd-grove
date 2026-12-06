/- Lean-first (no Rocq counterpart).

# `mvccfull`: the top-level robustness result, stated

`mvccfull_robust`: the example's closed theorem as an instance of the generic robustness statement
(`Robustness/Statement.lean`, `Robust crashing stable g threads bound`: in every execution of the
machines that may crash and restart and of those that never crash, each a fresh Go process, of
fewer than `bound` steps along which every machine keeps fewer than `threads` threads,
no thread is stuck and none has an unrecovered panic). This file only
states it (to audit); the proof is in
`Proof/github_com/mit_pdos/etcd_grove/examples/mvccfull/TopLevelRobustness.lean`.
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdserver
public import Proof.github_com.mit_pdos.etcd_grove.examples.mvccfull.TopLevelDefs
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

set_option synthInstance.maxSize 4096

set_option synthInstance.maxHeartbeats 400000

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI

section adequacy

attribute [local instance] etcdFsExts etcdFsExtsReal etcdFsExtsInterp etcdFsExtsReal_hasIdIssue
  etcdFsExtsReal_hasFs etcdFsExtsReal_hasClock

variable [go_gctx : GoGlobalContext]

/-- **`mvccfull_safe` as a robustness statement** (`Robustness.RobustWithAssumption`,
`Robustness/Statement.lean`): the program alone on one machine that never crashes, a fresh Go
process (`Robust`'s assumption): in every execution of fewer than `mvccfullSteps` (`2 ^ 48`) steps along
which fewer than `mvccfullThreads` (`2 ^ 28`) threads are live and every step satisfies etcd's
environment assumptions (`etcdEnvAssumption`), no thread is stuck and none has an unrecovered panic, so
none of the tester's checks fails.

**The program** (`mvccfullProgram r`, `TopLevelDefs.lean`): `mvccfull`'s initialization, then
`MainAt(r)`, which returns at once unless the directory `r` fits (`dirFits`); draws a configuration
`cfg` with the prefix `r + "/mvccfull"` and every other field any value (`drawConfig`); returns unless
`cfg` is in the proof's scope (`inScope`) and nothing is at any of the run's file paths; and
otherwise runs `Run(cfg)`.

**What it covers: every configuration in `inScope`'s range** (`examples/mvccfull/config.go`; exactly
`Run`'s scope `runCfgOk`): fewer than `2 ^ 38` log operations, `2·Readers + 4·Streams + 3 ≤ 2 ^ 28`
(a negative count is 0), the backend's batch limit at most `2 ^ 57` and the store's compaction batch
limit at most `2 ^ 56`, keys of length at most 37, values' padding at most `2 ^ 20` bytes, any number
of reads and watchers, any pauses, and every `Mix` whose read weights add up below `2 ^ 63` and
**exclude the corruption checker's hashes** (`Read`'s last weight not positive and some other
positive: `HashByRev`, `Hashes`, and `Run`'s final `hashes()`, excluded until stage F2 proves them).

**The bounds.** `mvccfullThreads`: a cap the proof needs (the backend's reader-slot pool and the
stores' reader tokens are sized for `2 ^ 28` threads), not a limit of the code. `mvccfullSteps`: the
proof's cap, the run's receipt budget (`n` steps take `n + 1` receipts).

**The assumptions.** The package assumptions of the translations (`mvccfull`'s, the server's, the
cache's) and the `os` structs' field layouts, trusted; the file system at start (`Hfs`, `Fs.FsInit`) with `r` one of its roots (`Hr`). The extensions
are the etcd examples' (`etcdFsExts`), each with its own semantics (`etcdFsExtsReal`).

**The environment assumptions** (`etcdEnvAssumption`, `Proof/.../examples/lib/etcdstart/FsExts.lean`, on
every step of the execution; an execution that takes a step they exclude is covered up to that step;
until 2026-12-04 the file extension's semantics restricted by them, `etcdFsSem`, #50): no file operation
returns an I/O error where it could succeed (`NoIoErr`), **no file reaches ext4's largest file size**, 16 TiB (`NoFileMax`, 2026-12-05, #50: covered executions
exclude a WAL or bbolt file, or any other, reaching that limit: no `pwrite` at or past `maxBytes` and no
`ftruncate` or `fallocate` past it, on any file; such an execution is covered up to that call, which can
only fail, not after), and no `flock`/`mmap`/`munmap`
error (`NoMapLockErr`); the crash conditions (`etcdCQ`) are vacuous: the machine does not crash. And the initial-state assumptions, plain conditions on the
machine's initial state written in the statement: `ETCD_VERIFY` unset or empty (`HEnv`), gRPC's binary
logging off (`Hbinlog`, `GRPC_BINARY_LOG_FILTER` unset or empty), and, the line before the conclusion, the process is launched with `GODEBUG`'s
`fips140` setting unset or `off` (`crypto.fips140.godebugFips140`, Perennial's opaque text of the
setting). Go reads it once, at `crypto/internal/fips140`'s `init` (raft, in the server, imports
`crypto/rand`), and it cannot change afterwards; any value other than `on`, `only`, `debug`, `off` or
`""` panics there, and `on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not
describe. -/
def mvccfull_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.mvccfull.Assumptions]
    [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
     (r : GoString)
    (σ : state) (g : GlobalState) (Hfs : Fs.FsInit (extLocal Fs.fsExt σ.world))
    -- initial-state assumption: `ETCD_VERIFY` unset or empty (its value enables no check)
    (HEnv : (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    -- initial-state assumption: the environment does not set `GRPC_BINARY_LOG_FILTER` (gRPC's binary logging off)
    (Hbinlog : (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"") (j0 : Fs.Ino)
    (Hr : (r, j0) ∈ (extLocal Fs.fsExt σ.world).fs.roots),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.RobustWithAssumption etcdEnvAssumption [] [(mvccfullProgram r, σ)] g
      (threads := mvccfullThreads) (bound := mvccfullSteps)

end adequacy
end EtcdGrove
end Perennial

end
