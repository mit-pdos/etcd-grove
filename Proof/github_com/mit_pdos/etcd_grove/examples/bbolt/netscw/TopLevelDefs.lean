/- Lean-first (no Rocq counterpart).

# `bbolt/netscw`: the definitions its top-level statement is written in

The statement's definitions (the Spec file imports this module; trusted, to audit with it): the
deployment as the programs receive it (Go's `netscw.Deployment`: `Deployment`, `deploymentLit`), the two
machines and their boot programs (`crashing`, `stable`), the semantics of the extensions
(`netscwSemantics`: the net extension's own, the Linux file extension's under `netscwFsSem`), a
machine's files (`fsOf`) and the two bounds (`netscwThreads`, `netscwStepBound`). No premise is on the
deployment: both programs check it (Go's `netscw.WellFormed`) and return if it fails.
-/
module

public import Robustness.Statement
public import Robustness.Bounds
public import GooseLang.Ext.NetFs.Adequacy
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import Spec.go_etcd_io.bbolt.CrashAssumption
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.bbolt.netscw

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial
namespace EtcdGrove
namespace bbolt_netscw

open NetFs

/-! ## The extensions -/

/-- **The Linux file extension's semantics here**: its steps restricted by `etcdSQ` (no file system
call fails: no I/O error, no error of `flock`, `mmap`, `munmap`; the etcd examples' premise on steps,
`etcdFsSem`'s), its crashes by bbolt's crash premise `bbolt.BoltCrashDb` (a meta page of a file named
`db` that validates after a crash is not torn: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`; trusted, a
property of the stock-ext4 configuration for a database opened writable and syncing, the only file named `db` the
programs write), and every machine's files at the start as on disk (`Fs.FsInit`, `fsSemWithS`'s
`initLocal`). -/
@[reducible] def netscwFsSem : ExtSemantics Fs.fsExt := Fs.fsSemWithS etcdSQ bbolt.BoltCrashDb

attribute [local instance] kvraftExts

/-- **The extensions' semantics**: the extensions are `kvraftExts` (`[Net.netExt, Fs.fsExt, reflectExt, clockExt]`:
the net extension, the Linux file extension, Go's reflection), the net extension's semantics its own
(every fault it allows), the file extension's `netscwFsSem`, reflection's its own (stateless). -/
@[reducible] def netscwSemantics : GooseSemantics :=
  ⟨(Net.net_semantics, netscwFsSem, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- The file extension is among the extensions (by computation). -/
instance netscwElemFs : ElemExt Fs.fsExt := ⟨rfl⟩

/-- A machine's Linux file system: the file extension's local state. -/
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

/-! ## The deployment, as the programs receive it -/

/-- Go's `netscw.Deployment`: the server's address, and the directory the server keeps its database
in (the file `dir/db`, on the server's machine). Which deployments the programs run is Go's
`netscw.WellFormed` (the address valid, `scw.AddrOk`); on any other both programs return at once. -/
structure Deployment where
  server : GoString
  dir : GoString

section programs
variable [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The deployment as a Go value**: the composite literal
`netscw.Deployment{Server: …, Dir: …}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  App (Val (GoInstruction (CompositeLiteral netscw.Deployment.ty)))
    (LiteralValue [fld go!"Server" go.string (Val #d.server), fld go!"Dir" go.string (Val #d.dir)])

variable [GoSemanticsFunctions]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The machine that may crash**: the server's (start state `σs`), running netscw's initialization,
then `netscw.Server(d)`; after a crash, the same program again. -/
def crashing (d : Deployment) (σs : state) : List (Expr × state) :=
  [(netscw.initialize' #() ;; (@! netscw.Server) (deploymentLit d), σs)]

open github_com.mit_pdos.etcd_grove.examples.bbolt in
/-- **The machine that never crashes**: the checker's (start state `σc`), running netscw's
initialization, then `netscw.Check(d)`. -/
def stable (d : Deployment) (σc : state) : List (Expr × state) :=
  [(netscw.initialize' #() ;; (@! netscw.Check) (deploymentLit d), σc)]

end programs

/-! ## The bounds -/

/-- **The step bound** (`2 ^ 63`): the checker's history clock (`history.clock`, an `int64` read and
incremented once per reading) wraps at `2 ^ 63` readings, which no execution of fewer steps reaches. -/
def netscwStepBound : Nat := 2 ^ 63

/-- **The thread bound** (`Robustness.rwmutexMaxReaders - 1`, `2 ^ 30 - 1`): every read transaction
holds a reader's slot of bbolt's `DB.mmaplock`, a `sync.RWMutex`, which admits fewer than `2 ^ 30`
readers at once; the server serves each connection in a goroutine of its own and the checker forks
clients without end, so the code's own limit is Go's. One fewer than Go's limit, an artifact of
Perennial's `RWMutex` model: bbolt's writer takes one more reader slot of `mmaplock` beyond the live
threads (the read lock of `freepages`' internal read transaction, at a rollback under
`NoFreelistSync`), which the model counts against the readers although Go admits it (no writer can be
pending then; B10, #88, approved by Upamanyu). -/
def netscwThreads : Nat := Robustness.rwmutexMaxReaders - 1

end bbolt_netscw
end EtcdGrove
end Perennial
