/- Lean-first (no Rocq counterpart).

# `bbolt/netscw`: bbolt's transactions over the network are strictly serializable and durable

**`netscw_robust`** (`examples/bbolt/netscw`), over every deployment `d` (`bbolt_netscw.Deployment`, Go's
`netscw.Deployment`: the server's address, the server's database directory), passed to both machines'
programs as a Go value (`deploymentLit d`). Both programs first check `d` (Go's `netscw.WellFormed`: the
address valid, `scw.AddrOk`, the net extension's `Net.addrOk`) and return at once if the check fails, so
the statement takes no assumption on `d`.

The machines (`bbolt_netscw.crashing d σs`, `bbolt_netscw.stable d σc`; `TopLevelDefs.lean`):

* the server (`σs`), **which may crash at any step and restart**, running `netscw.Server(d)` again: real
  bbolt (project `bbolt`'s pin of the fork) opened at `d.dir/db` with its default options (fsync at
  every commit), serving at `d.server` a one-shot transaction (`db.Update`, `db.View`) or an
  interactive session (`db.Begin`, then operations, then `Commit` or `Rollback`, each a round trip) per
  connection, each on a goroutine of its own, a session rolled back once its connection fails or idles;
* the checker (`σc`), which never crashes: `netscw.Check(d)` runs rounds forever. Each forks a random
  number of clients (any number, at least one) that run random transactions of the four kinds
  concurrently (Get, Put, Delete, a conditional Put, forward and backward range scans, a dump by
  `ForEach`, creating and deleting buckets at any depth, on a few names, values up to four pages), each
  over a connection of its own (dialed again until the server answers); once they are done, an audit
  (a `View` dumping the whole database, tried again until answered) ends the round; and Check **panics
  unless porcupine finds the round's history linearizable** against bbolt's sequential model
  (`netscw.modelFrom`: transactions as atomic steps on a tree of buckets; an operation's result, bbolt's
  error included, as bbolt answers it; a transaction whose end was not acknowledged with an unknown
  outcome) started from the database the previous round's audit read (empty for the first). An
  unknown-outcome writable transaction stays pending in every later round's history (it may still
  commit), so the check is sound with an ever-growing number of rounds, and every round checks the
  durability of every earlier round's acknowledged commits, through the audit chain.

So in every execution of fewer than `netscwStepBound` (`2 ^ 63`) steps along which each machine keeps
fewer than `netscwThreads` (`2 ^ 30 - 1`) live threads and every step satisfies the environment assumptions below, no thread of either machine is
stuck and none has an unrecovered panic (`RobustWithAssumption`, `Robustness/Statement.lean`, judged
against the extensions' own semantics): every round's history is strictly
serializable, every acknowledged commit survives the server's crashes (power losses included), and
the server (bbolt included) never panics, under every crash and restart of the server and every fault
the net extension allows.
Safety only: a round whose client never gets an answer keeps the checker waiting, which the theorem allows.

**The bounds** (`TopLevelDefs.lean`): steps below `2 ^ 63`, where the checker's `int64` history clock
would wrap; threads below `Robustness.rwmutexMaxReaders - 1` (`2 ^ 30 - 1`): bbolt's `mmaplock` (a
`sync.RWMutex`, held by every read transaction) admits `2 ^ 30 - 1` readers, a limit of the code since
both programs fork without end, and one fewer for bbolt's writer's own read lock of `mmaplock`
(`freepages`), which Perennial's `RWMutex` model counts.

**The start condition** (the one line before the conclusion): on the server's machine, `d.dir` is a root
of its file system with nothing in it. `Robust` itself requires every machine to be a fresh Go process
and the machines and the network to start in their extensions' initial states (no listener, no
connection; the files as on disk, `Fs.FsInit`).

**The extensions are fixed**: `kvraftExts` (the net extension, the Linux file extension, Go's
reflection), each at its own semantics (`kvraftExtsSemantics`). **The environment assumptions**
(`Fs.EnvAssumption etcdSQ bbolt.BoltCrashDb`, on every step of the execution; an execution that takes a step
they exclude is covered up to that step; until 2026-12-04 the file extension's semantics restricted by
them, `netscwSemantics`, #50): no file operation returns an I/O error where it could succeed and no
`flock`/`mmap`/`munmap` error (`etcdSQ`: `NoIoErr`, `NoMapLockErr`), and every crash keeps bbolt's crash
condition `bbolt.BoltCrashDb` (a validating meta page of a file named `db` is not torn). Their environment, in prose: one server per file system, nothing else
touches its tree, and a crashed server's file system is synced before it restarts or loses power
(the stock-ext4 configuration: Linux 7.0, ext4 with its defaults); the net extension's closed world (no process
outside the deployment listens at or dials the server's address).

**Trusted** beyond Lean's axioms and these extensions' semantics: the Goose translations of the programs
and of what they reach (netscw, bbolt, porcupine, `scw`, the standard library's models), the trusted
`net` model, the package assumptions the statement takes (`netscw.Assumptions`, which includes those of
every package netscw imports), bbolt's crash assumption, and `TopLevelDefs.lean`'s definitions.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.netscw.TopLevelDefs
public import GooseLang.Ext.Fs.EnvAssumption

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial
namespace EtcdGrove
namespace bbolt_netscw

open NetFs

attribute [local instance] kvraftExts kvraftExtsSemantics

/-- **netscw is robust** (see the file header). -/
def netscw_robust.spec : Prop :=
  ∀ [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.bbolt.netscw.Assumptions]
    (d : Deployment) (σs σc : state) (g : GlobalState),
    -- initial state: `d.dir` is a root of the server machine's file system, with nothing in it
    (d.dir ∈ (fsOf σs).fs.roots.map (·.1) ∧ ∀ c, (fsOf σs).lookup (joinPath d.dir [c]) = none) →
    Robustness.RobustWithAssumption (Fs.EnvAssumption etcdSQ bbolt.BoltCrashDb)
      (crashing d σs) (stable d σc) g netscwThreads netscwStepBound

end bbolt_netscw
end EtcdGrove
end Perennial
