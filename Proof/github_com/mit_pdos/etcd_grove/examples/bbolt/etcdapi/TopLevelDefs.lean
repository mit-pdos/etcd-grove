/- Lean-first (no Rocq counterpart).

# `bbolt/etcdapi`: the definitions its top-level statement is written in

The statement's definitions (the Spec file imports this module; trusted, to audit with it): the
deployment as the programs receive it (Go's `etcdapi.Deployment`: `Deployment`, `deploymentLit`), the two
machines and their boot programs (`crashing`, `stable`), the semantics of the extensions
(`etcdapiSemantics`: the net extension's own, the Linux file extension's under `etcdapiFsSem`), a
machine's files (`fsOf`) and the two bounds (`etcdapiThreads`, `etcdapiStepBound`). No premise is on the
deployment: both programs check it (Go's `etcdapi.WellFormed`) and return if it fails.
-/
module

public import Robustness.Statement
public import Robustness.Bounds
public import GooseLang.Ext.NetFs.Adequacy
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import Spec.go_etcd_io.bbolt.CrashAssumption
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open NetFs

/-! ## The extensions -/

/-- **The Linux file extension's semantics here**: its steps restricted by `etcdSQ` (no file system
call fails: no I/O error, no error of `flock`, `mmap`, `munmap`; the etcd examples' premise on steps,
`etcdFsSem`'s), its crashes by bbolt's crash premise `bbolt.BoltCrashDb` (a meta page of a file named
`db` that validates after a crash is not torn: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`; trusted, a
property of the stock-ext4 configuration for a database opened writable and syncing; the files named `db` the
programs write are the database, opened so, and defragmentation's temporary database, written with
`NoSync` under the name `db.tmp` and renamed to `db` only once synced and closed), and every machine's
files at the start as on disk (`Fs.FsInit`, `fsSemWithS`'s
`initLocal`). -/
@[reducible] def etcdapiFsSem : ExtSemantics Fs.fsExt := Fs.fsSemWithS etcdSQ bbolt.BoltCrashDb

attribute [local instance] kvraftExts

/-- **The extensions' semantics**: the extensions are `kvraftExts` (`[Net.netExt, Fs.fsExt, reflectExt, clockExt]`:
the net extension, the Linux file extension, Go's reflection), the net extension's semantics its own
(every fault it allows), the file extension's `etcdapiFsSem`, reflection's its own (stateless). -/
@[reducible] def etcdapiSemantics : GooseSemantics :=
  ⟨(Net.net_semantics, etcdapiFsSem, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- The file extension is among the extensions (by computation). -/
instance etcdapiElemFs : ElemExt Fs.fsExt := ⟨rfl⟩

/-- A machine's Linux file system: the file extension's local state. -/
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

/-! ## The deployment, as the programs receive it -/

/-- Go's `etcdapi.Deployment`: the server's address, and the directory the server keeps its database
in (the file `dir/db`, on the server's machine). Which deployments the programs run is Go's
`etcdapi.WellFormed` (the address valid, `scw.AddrOk`); on any other both programs return at once. -/
structure Deployment where
  server : GoString
  dir : GoString

section programs
variable [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The deployment as a Go value**: the composite literal
`etcdapi.Deployment{Server: …, Dir: …}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  App (Val (GoInstruction (CompositeLiteral etcdapi.Deployment.ty)))
    (LiteralValue [fld go!"Server" go.string (Val #d.server), fld go!"Dir" go.string (Val #d.dir)])

variable [GoSemanticsFunctions]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The machine that may crash**: the server's (start state `σs`), running etcdapi's initialization,
then `etcdapi.Server(d)`; after a crash, the same program again. -/
def crashing (d : Deployment) (σs : state) : List (Expr × state) :=
  [(etcdapi.initialize' #() ;; (@! etcdapi.Server) (deploymentLit d), σs)]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The machine that never crashes**: the checker's (start state `σc`), running etcdapi's
initialization, then `etcdapi.Check(d)`. -/
def stable (d : Deployment) (σc : state) : List (Expr × state) :=
  [(etcdapi.initialize' #() ;; (@! etcdapi.Check) (deploymentLit d), σc)]

end programs

/-! ## The bounds -/

/-- **The step bound** (`2 ^ 60`): porcupine's verified `CheckOperations` needs a history of fewer than
`2 ^ 60` operations (`HistOk`), and a round's history grows by at most one operation per step (the time
receipts). Interim (Upamanyu, #88 7454979800): the checker's own limit is its `int64` history clock's
`2 ^ 63`, and porcupine's Go code's `|ops| < 2 ^ 62`; raising `HistOk` to that limit (with `2·|ops| ≤`
receipts) brings the bound back to `2 ^ 63`, a tracked follow-up (`notes/STATUS.md`). -/
def etcdapiStepBound : Nat := 2 ^ 60

/-- **The thread bound** (`Robustness.rwmutexMaxReaders - 1`, `2 ^ 30 - 1`): every read transaction
holds a reader's slot of bbolt's `DB.mmaplock`, and every connection's transaction one of the server's
`mu`, both `sync.RWMutex`es, which admit fewer than `2 ^ 30` readers at once; the server serves each
connection in a goroutine of its own and the checker forks clients without end, so the code's own
limit is Go's. One fewer than Go's limit, an artifact of Perennial's `RWMutex` model: bbolt's writer
takes one more reader slot of `mmaplock` beyond the live threads (the read lock of `freepages`' internal
read transaction, at a rollback under `NoFreelistSync`), which the model counts against the readers
although Go admits it (no writer can be pending then; B10, #88, approved by Upamanyu). That read
transaction is `db.freepages()`'s (bbolt `db.go:1492`), reached from `Tx.rollback` when the freelist is
not synced (`tx.go:343`, `NoSyncReload`) and from `loadFreelist` at `Open` (`db.go:517`). -/
def etcdapiThreads : Nat := Robustness.rwmutexMaxReaders - 1

end bbolt_etcdapi
end EtcdGrove
end Perennial
