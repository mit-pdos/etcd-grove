/- Lean-first (no Rocq counterpart).

# `bbolt/etcdapi`: bbolt's transactions, used as etcd's backend uses them, are strictly serializable and durable

**`bbolt_etcd_robust`** (`examples/bbolt/etcdapi`), over every deployment `d` (`bbolt_etcdapi.Deployment`, Go's
`etcdapi.Deployment`: the server's address, the server's database directory), passed to both machines'
programs as a Go value (`deploymentLit d`). Both programs first check `d` (Go's `etcdapi.WellFormed`: the
address valid, `scw.AddrOk`, the net extension's `Net.addrOk`) and return at once if the check fails, so
the statement assumes nothing of `d`'s address. Of `d.dir` it makes one initial-state assumption, stated
in the start condition below: `d.dir` is a root of the server machine's file system, empty at start.

The workload uses only the part of bbolt's API that etcd's backend (`server/storage/backend` at
`etc/goose.py`'s etcd pin) uses, the way it uses it (the package comment of `etcdapi.go` lists each call
with its etcd call sites): `bolt.Open` with etcd's options; `Begin`, `Commit`, `Rollback`, `View`;
top-level buckets only (`CreateBucketIfNotExists`, `Bucket`, `DeleteBucket`); `Put`, `Get`, `Delete`,
`ForEach`, `FillPercent`; a bucket's cursor by `Seek`/`Next` and `First`/`Next`, the root's by
`First`/`Next`; `Tx.WriteTo`; a read-only transaction shared by concurrent goroutines; and, in
defragmentation, `bolt.Open` with `NoSync`, `DB.Sync` and `DB.Close`.

The machines (`bbolt_etcdapi.crashing d σs`, `bbolt_etcdapi.stable d σc`; `TopLevelDefs.lean`):

* the server (`σs`), **which may crash at any step and restart**, running `etcdapi.Server(d)` again: real
  bbolt (project `bbolt`'s pin of the fork) opened at `d.dir/db` with etcd's options (MAP_POPULATE,
  `NoFreelistSync`, a 10 GiB initial mmap, the map freelist; fsync at every commit), serving one request
  per connection, each on a goroutine of its own: a transaction of one round trip (`Begin`, operations,
  `Commit` or `Rollback`; a `View`; a read-only transaction whose operations run on concurrent goroutines),
  an interactive session (`Begin`, then operations, then the end, each a round trip; rolled back once
  its connection fails or idles), or a defragmentation (etcd's blocking `defrag`: the database copied
  into `d.dir/db.tmp` opened with `NoSync`, which is synced, closed, renamed over `d.dir/db`, the
  directory synced, and the database reopened). As etcd's backend, the server panics if a write it
  makes in an existing top-level bucket fails, if `DeleteBucket` fails but for `ErrBucketNotFound`, if
  `Rollback` of an open transaction fails, or if a step of defragmentation after the database is closed
  fails;
* the checker (`σc`), which never crashes: `etcdapi.Check(d)` runs rounds forever. Each forks a random
  number of clients (any number, at least one) that run random requests of the seven kinds concurrently
  (operations: `Get`, `Put`, `Delete`, etcd's ranges and scans from the first key, a bucket's `ForEach`,
  the whole database read as etcd's `Hash` reads it or through a snapshot (`Tx.WriteTo` into a file,
  opened by `bolt.Open` and read the same way), creating and deleting top-level buckets, on a few
  names, values up to four pages), each over a connection of its own (dialed again until the server
  answers); once they are done, an audit (a `View` reading the whole database, tried again until
  answered) ends the round; and Check **panics unless porcupine finds the round's history
  linearizable** against bbolt's sequential model (`etcdapi.modelFrom`: transactions as atomic steps on
  a map of top-level buckets; a defragmentation a read-only step with no operation; a request whose end
  was not acknowledged, or one of whose operations failed in the environment, with an unknown outcome)
  started from the database the previous round's audit read (empty for the first). An unknown-outcome
  writable transaction stays pending in every later round's history (it may still commit), so the check
  is sound with an ever-growing number of rounds, and every round checks the durability of every
  earlier round's acknowledged commits, through the audit chain.

So in every execution within the step bound along which each machine stays within the thread bound
(both below) and every step satisfies the environment assumptions below, no thread of either machine is
stuck and none has an unrecovered panic (`RobustWithAssumption`, `Robustness/Statement.lean`, judged
against the extensions' own semantics): every round's history is strictly
serializable, every acknowledged commit survives the server's crashes (power losses included) and
defragmentations, a snapshot holds its transaction's database, and the server (bbolt included) never
panics, under every crash and restart of the server and every fault the net extension allows.
Safety only: a round whose client never gets an answer keeps the checker waiting, which the theorem
allows.

**The bounds** (`TopLevelDefs.lean`). The step bound, `etcdapiStepBound`: steps below `2 ^ 60`, where porcupine's verified check stops
applying (`HistOk`: a round's history shorter than `2 ^ 60`; interim, below the checker's `int64` clock's
`2 ^ 63`, #88 7454979800). The thread bound, `etcdapiThreads`: fewer than `Robustness.rwmutexMaxReaders - 1`
(`2 ^ 30 - 1`) live threads per machine, because a `sync.RWMutex` admits
`2 ^ 30 - 1` readers (bbolt's `mmaplock`, held by every read transaction, and the server's `mu`, held by
every connection's transaction), a limit of the code since both programs fork without end, and one fewer
for bbolt's writer's own read lock of `mmaplock` (`freepages`), which Perennial's `RWMutex` model counts.

**The start condition** (the one line before the conclusion): on the server's machine, `d.dir` is a root
of its file system with nothing in it. `Robust` itself requires every machine to be a fresh Go process
and the machines and the network to start in their extensions' initial states (no listener, no
connection; the files as on disk, `Fs.FsInit`).

**The extensions are fixed**: `kvraftExts` (the net extension, the Linux file extension, Go's
reflection, the machines' monotonic clocks `clockExt`), each at its own semantics (`kvraftExtsSemantics`). **The environment assumptions**
(`Fs.EnvAssumption etcdSQ bbolt.BoltCrashDb`, on every step of the execution; an execution that takes a step
they exclude is covered up to that step): no file operation returns an I/O error where it could succeed and no
`flock`/`mmap`/`munmap` error (`etcdSQ`: `NoIoErr`, `NoMapLockErr`), and every crash keeps bbolt's crash
condition `bbolt.BoltCrashDb` (a validating meta page of a file named `db` is not torn). Their environment, in prose: one server per file system, nothing else
touches its tree, and a crashed server's file system is synced before it restarts or loses power
(the stock-ext4 configuration: Linux 7.0, ext4 with its defaults); the net extension's closed world (no process
outside the deployment listens at or dials the server's address).

**Trusted** beyond Lean's axioms and these extensions' semantics: the Goose translations of the programs
and of what they reach (etcdapi, bbolt, porcupine, `scw`, `os`, `syscall`, the standard library's
models), the trusted `net` model, the package assumptions the statement takes (`etcdapi.Assumptions`,
which includes those of every package etcdapi imports), bbolt's crash assumption, and `TopLevelDefs.lean`'s
definitions.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.TopLevelDefs
public import GooseLang.Ext.Fs.EnvAssumption

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open NetFs

attribute [local instance] kvraftExts kvraftExtsSemantics

/-- **bbolt, used as etcd's backend uses it, is robust** (see the file header). -/
def bbolt_etcd_robust.spec : Prop :=
  ∀ [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
    (d : Deployment) (σs σc : state) (g : GlobalState),
    -- initial state: `d.dir` is a root of the server machine's file system, with nothing in it
    (d.dir ∈ (fsOf σs).fs.roots.map (·.1) ∧ ∀ c, (fsOf σs).lookup (joinPath d.dir [c]) = none) →
    Robustness.RobustWithAssumption (Fs.EnvAssumption etcdSQ bbolt.BoltCrashDb)
      (crashing d σs) (stable d σc) g etcdapiThreads etcdapiStepBound

end bbolt_etcdapi
end EtcdGrove
end Perennial
