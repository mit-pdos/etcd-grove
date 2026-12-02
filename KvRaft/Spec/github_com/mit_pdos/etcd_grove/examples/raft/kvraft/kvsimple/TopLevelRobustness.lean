/- Lean-first (no Rocq counterpart).

**kvsimple: raft keeps a client's writes under random reconfigurations and crashes**
(`examples/raft/kvraft/kvsimple`), over every deployment `d` (`kvsimple_dist.Deployment`, Go's
`kvsimple.Deployment`: the replicas' addresses, the initial voters, the replicas' directory, the
number of reconfiguration clients), passed to every machine's program as a Go value
(`deploymentLit d`). Every program first checks `d` (Go's `kvsimple.WellFormed`: the addresses valid
(`Net.addrOk`) and distinct, fewer than `2 ^ 32`, the voters `1 … voters` among them, `voters ≥ 1`, the
directory shorter than `2 ^ 39` bytes; any number of reconfiguration clients) and returns at once if
the check fails, so the statement takes no premise on `d`.

The machines (`kvsimple_dist.crashing d σ`, `kvsimple_dist.stable d σ`):

* replica `i + 1` (`σ i`, `i < d.replicas.length`), **which may crash at any step and restart**,
  running `kvsimple.Replica(d, i)` again: kvraft's replica (`kvraft.RunNode`: the real raft, its
  messages over TCP, its state in a file of `d.dir`, restarted from that file), with raft's options
  fixed (pre-vote, check-quorum, step-down on removal; 1 MiB messages and committed batches, 256
  messages in flight);
* the checker (`σ n`, `n = d.replicas.length`), which never crashes: `kvsimple.Check(d)` runs a fixed
  sequence of four Puts of distinct values to two keys, and after each one reads both keys twice, by a
  Get through raft's log and by a Read through a read index, each operation retried at random
  replicas until one answers; it **panics unless every read returns the value of the latest Put to its
  key** (`""` before the first);
* reconfiguration client `r` (`σ (n + 1 + r)`, `r < d.reconfigurers`), which never crashes:
  `kvsimple.Reconfigure(d)` proposes, forever, at random replicas after random pauses, random
  configuration changes (one to three voters or learners added or replicas removed, entering a joint
  configuration or not; or leaving one).

The checker is the only client that writes, and it runs one operation at a time, so comparing each
read with its own latest Put is a linearizability check of its operations: no porcupine, no history.

In every execution of fewer than `kvsimpleStepBound` steps (every machine keeping fewer than
`kvsimpleThreads` live threads, which excludes nothing), no thread of any machine is stuck and none
has a top-level panic (`Robust`, `Robustness/Statement.lean`). Since the checker panics on a wrong
read, this says every read returns the latest write, under every crash and restart of the replicas,
every reconfiguration and every fault the net extension allows. The replicas' own panics (raft's
assertions, a file kvraft did not write) are excluded too. Safety only: an operation never answered
keeps the checker retrying, which the theorem allows.

**The bounds** are kvraft's proof's. Steps: fewer than `2 ^ 61`, the most it allows (raft's cluster
invariant needs `receiptBound + bootLen ≤ 2 ^ 61`, `readyFits_intro`). Threads: `kvsimpleStepBound +
1`: a machine starts with one thread and each step forks at most one.

**The start conditions** (the two plain lines before the conclusion): on every replica's machine,
`d.dir` is a root of its file system with nothing in it (`kvraft_robust`'s); and every process is
launched with `GODEBUG`'s `fips140` setting unset or `off` (`crypto.fips140.godebugFips140`, read once
at `crypto/internal/fips140`'s `init`, which raft's `crypto/rand` runs; any other value panics there or
turns on a mode the models do not describe). `Robust` itself requires every machine to be a fresh Go
process and the machines and the network to start in their extensions' initial states (no listener,
no connection; the files as on disk).

**The extensions are fixed**: the net extension and the Linux file extension (`kvraftExts`). Their
environment, in prose: one replica per file system, nothing else touches its tree, and a crashed
replica's file system is synced before it restarts (configuration C: Linux 7.0, ext4 with its
defaults); the net extension's closed world (no process outside the deployment listens at or dials
the replicas' addresses).

**Trusted** beyond Lean's axioms and these extensions' semantics: the Goose translations of the
programs and of what they reach (kvsimple, kvraft, raft-noax's raft, `durable`, the standard library's
models), the trusted `net` model, and the package assumptions the statement takes (`kvsimple.Assumptions`,
which includes those of every package kvsimple imports); this file's definitions.
-/
module

public import GooseLang.Ext.NetFs.Adequacy
public import KvRaft.GeneratedProof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.iris.style.nameCheck false

namespace Perennial

open NetFs

namespace kvsimple_dist

attribute [local instance] kvraftExts

/-! ## The deployment, as the programs receive it -/

/-- Go's `kvsimple.Deployment`: replica `i + 1` listens at `replicas[i]`; replicas `1 … voters` are
the initial configuration's voters; each replica keeps its file in `dir` on its own machine;
`reconfigurers` machines run `Reconfigure`. Which deployments the programs run is Go's
`kvsimple.WellFormed` (the file header); on any other every program returns at once. -/
structure Deployment where
  replicas : List GoString
  voters : w64
  dir : GoString
  reconfigurers : w64

/-! ## The programs -/

section programs
variable [GoGlobalContext]

open github_com.mit_pdos.etcd_grove.examples.raft.kvraft in
/-- **The deployment as a Go value**: the composite literal
`kvsimple.Deployment{Replicas: []string{…}, Voters: …, Dir: …, Reconfigurers: …}`, field for field `d`. -/
def deploymentLit (d : Deployment) : Expr :=
  let lit (t : go.GoType) (es : List keyed_element) :=
    App (Val (GoInstruction (CompositeLiteral t))) (LiteralValue es)
  let fld (n : GoString) (t : go.GoType) (e : Expr) :=
    KeyedElement (some (KeyField n)) (ElementExpression t e)
  lit kvsimple.Deployment.ty
    [fld go!"Replicas" (go.GoType.SliceType go.string)
       (lit (go.GoType.SliceType go.string)
         (d.replicas.map fun a => KeyedElement none (ElementExpression go.string (Val #a)))),
     fld go!"Voters" go.uint64 (Val #d.voters),
     fld go!"Dir" go.string (Val #d.dir),
     fld go!"Reconfigurers" go.uint64 (Val #d.reconfigurers)]

variable [GoSemanticsFunctions]

open github_com.mit_pdos.etcd_grove.examples.raft.kvraft in
/-- **The machines that may crash**: replica `i + 1`'s (`σ i`, `i < d.replicas.length`), running
kvsimple's initialization, then `kvsimple.Replica(d, i)`; after a crash, the same program again. -/
def crashing (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  (List.range d.replicas.length).map fun (i : Nat) =>
    (kvsimple.initialize' #() ;; (@! kvsimple.Replica) (deploymentLit d) #(W64 i), σ i)

open github_com.mit_pdos.etcd_grove.examples.raft.kvraft in
/-- **The machines that never crash**: the checker's (`σ n`, `n = d.replicas.length`), running
`kvsimple.Check(d)`, and reconfiguration client `r`'s (`σ (n + 1 + r)`, `r < d.reconfigurers`), running
`kvsimple.Reconfigure(d)`, each after kvsimple's initialization. -/
def stable (d : Deployment) (σ : Nat → state) : List (Expr × state) :=
  let n := d.replicas.length
  (kvsimple.initialize' #() ;; (@! kvsimple.Check) (deploymentLit d), σ n) ::
    (List.range d.reconfigurers.toNat).map fun (r : Nat) =>
      (kvsimple.initialize' #() ;; (@! kvsimple.Reconfigure) (deploymentLit d), σ (n + 1 + r))

end programs

section fs
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasFs

/-- A machine's Linux file system: the file extension's local state. -/
abbrev fsOf (σ : state) : Fs.OsState := extLocal Fs.fsExt σ.world

end fs

/-- The step bound, the most kvraft's proof allows (the file header). -/
def kvsimpleStepBound : Nat := 2 ^ 61

/-- The thread bound, which excludes nothing under `kvsimpleStepBound` steps (the file header). -/
def kvsimpleThreads : Nat := kvsimpleStepBound + 1

end kvsimple_dist

/-! ## The statement -/

namespace github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple

open kvsimple_dist

attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs

/-- **kvsimple is robust** (see the file header). -/
def kvsimple_robust.spec : Prop :=
  ∀ [GoGlobalContext] [GoLocalContext] [go.Semantics]
    [github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
    (d : kvsimple_dist.Deployment) (σ : Nat → state) (g : GlobalState),
    (∀ i < d.replicas.length,                                  -- d.dir is an empty root
      d.dir ∈ (fsOf (σ i)).fs.roots.map (·.1) ∧
      ∀ c, (fsOf (σ i)).lookup (joinPath d.dir [c]) = none) →
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.Robust (crashing d σ) (stable d σ) g kvsimpleThreads kvsimpleStepBound

end github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple
end Perennial
