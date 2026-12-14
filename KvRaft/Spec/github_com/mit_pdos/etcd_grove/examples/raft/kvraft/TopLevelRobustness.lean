/- Lean-first (no Rocq counterpart).
# `raft/kvraft`: the top-level robustness theorem, stated (2026-11-22)

`kvraft_robust`: kvraft (`examples/raft/kvraft`: kvdurable's replicated key-value store on raft, every
replica a process of its own talking to its peers and clients over TCP, its durable state in files)
as an instance of the generic robustness statement (`Robustness/Statement.lean`, `Robust crashing
stable g threads bound`); `kvraft_robust_example`, its instance at one deployment. This file only
states them (the file to audit); the definitions they name are in
`KvRaft/Proof/.../kvraft/TopLevelDefs.lean`, the proofs in `KvRaft/Proof/.../kvraft/TopLevelRobustness.lean`.
The statement was agreed with the user on 2026-11-20 (`notes/kvraft-robust-goal.md`); adapted here to
`Robust`'s thread bound (none: `threads := bound + 1`, as kvdurable's) and to the decided bound on
`MaxInflightMsgs` (`< 2^62`, raft's `RestartNode`'s; Go's `ValidCluster` checks it); its premises on
the configuration replaced by the programs' own checks on 2026-11-24.

**What it says.** Replica `i + 1` runs `kvraftReplicaProgram` (kvraft's initialization, then
`RunNode(i + 1, addrs, dir, <raft's options>)`) on a machine of its own that may crash at any step
and restart (with its program), listening at the `i`-th address of `addrs`; one client machine
that never crashes runs `kvcheckProgram` (kvcheck's initialization, then `Check(addrs, voters)`).
`Check` is the test's driver: 4 clients of 100 random Put/Get/Read operations through random
replicas (retried until answered), configuration changes and leadership disruptions, its history
traced with a counter clock and checked by porcupine with no timeout; it **panics unless porcupine
answers `Ok`**. So "no thread of any machine has a top-level panic" includes: the client's history
is linearizable against kvraft's model.

**How the replicas write their files** (2026-11-29, #64: the program changed, not this text). Each
replica keeps its durable state in one file, written whole (`durable.Write`) per write. A `Ready` raft
needs written is written as `Replica.run` says (`examples/raft/kvraft/split.go`): one with no
snapshot whose term and vote are unchanged is always **split**, in the order raft's README gives:
first its entries with the previous HardState, then the new HardState, two durable writes, so a crash
between them keeps the entries without the commit that covered them; one that changes the term or
the vote, or installs a snapshot, is written **atomically** (one write); a commit-only change is
still written one time in two. Not covered: a torn prefix of a `Ready`'s entries, a term or vote
change torn from its entries (which can make raft panic after a restart), a snapshot written apart
from its HardState. Until 2026-11-29 every `Ready` was written atomically; that program is no longer
verified separately.

**The configuration is checked by the programs, not by premises** (2026-11-24). Both programs return
at once, doing nothing, on a configuration they cannot run: `Check` unless the addresses (`addrs`
split at its commas, as the programs see them) are distinct, each canonical `a.b.c.d:p` (IPv4
unicast, port nonzero and below the ephemeral range), fewer than `2^32`, with the bootstrap voters
among them (Go's `kvraft.ValidAddrs`); `RunNode` unless, besides, raft's options are valid
(`kvraft.ValidCluster`: `ClusterConfig.Ok`), its id is one of the replicas, and `dir` is shorter than
`2^39` bytes (durable's path bound; Linux's `PATH_MAX` is 4096). So the theorem covers every
configuration, and its coverage of the real runs is the Go checks' (`examples/raft/kvraft`'s
`validate_test.go` shows the example's configuration and random valid ones pass them).

**The premises.** On every replica's machine, `dir` a root of its file system with nothing in it. `Robust` itself requires every machine to be a fresh Go process (one context
`lctx`) and the machines and the network to start in their extensions' initial states (no
listener, no connection; the files as on disk), which the extensions' semantics state
(`Net.net_semantics`, `Fs.fs_semantics`: their `initLocal`/`initGlobal`, 2026-11-22).

**The extensions are fixed**: the net extension and the Linux file extension (`kvraftExts`), and
nothing else. Their trusted semantics assume an environment, stated here in prose:
- the file extension's (`GooseLang/Ext/Fs/Impl.lean`, its header): one replica per file system,
  nothing else touches its tree, and a killed process's file system is synced before it restarts
  (the stock-ext4 configuration: Linux 7.0, ext4 with its defaults, `notes/axiom-review/fs-config/`);
- the net extension's closed world: no process outside the deployment listens at or dials the
  replicas' addresses.

**Trusted beyond Lean's axioms and these extensions' semantics**: the Goose translations of the
programs and of the packages they reach (kvraft, kvcheck, raft-noax's raft, `durable`, porcupine,
lintest, gokv's `trusted_proph`, the standard library's models), the trusted `net` model, and the
package-assumption instances the statement takes (`kvcheck.Assumptions`, which includes those of
every package kvcheck imports, kvraft's among them).

Safety only: an operation no replica ever answers keeps `Check` running (no deadline), which the
theorem allows.

**The `fips140` setting** (a premise on the machines' initial state, the plain line before the
conclusion): every process is launched with `GODEBUG`'s `fips140` setting unset or `off`
(`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting). The model has one
`godebugFips140` for all machines, which is the same condition on each of them. Go reads the setting
once, at `crypto/internal/fips140`'s `init` (which the program runs: raft imports `crypto/rand`), and it
cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or `""` panics there;
`on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not describe.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.TopLevelDefs
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace kvraft

open NetFs

section statement
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs
variable [go_gctx : GoGlobalContext]

/-- **kvraft is robust** (see the file header). Replica `i + 1` listens at `replicas[i].1` and runs on
the machine `replicas[i].2`; the client runs on the machine `σc`. The replicas write each `Ready` with
no snapshot whose term and vote are unchanged split (its entries with the previous HardState, then
the new HardState), and every other one atomically (see the file header for what is not covered). -/
def kvraft_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions],
  ∀ (cl : ClusterConfig) (dir : GoString) (replicas : List (GoString × state)) (σc : state)
    (g : GlobalState),
    (∀ a σ, (a, σ) ∈ replicas →
      dir ∈ (fsOf σ).fs.roots.map (·.1) ∧                 -- dir is an empty root
      ∀ c, (fsOf σ).lookup (joinPath dir [c]) = none) →
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    let addrs := List.intercalate go!"," (replicas.map (·.1))
    Robustness.Robust
      (replicas.mapIdx fun i p => (kvraftReplicaProgram cl addrs dir (W64 ((i : Int) + 1)), p.2))
      [(kvcheckProgram cl addrs, σc)]
      g (threads := 2 ^ 61 + 1) (bound := 2 ^ 61)

/-- The example deployment's options: 5 replicas, 3 of them bootstrap voters (the driver adds the
others). -/
def exampleConfig : ClusterConfig :=
  { voters := 3, preVote := true, checkQuorum := true, stepDownOnRemoval := true,
    maxSizePerMsg := 1048576, maxCommittedSizePerReady := 1048576, maxInflightMsgs := 256 }

/-- **kvraft is robust, an example**: replicas 1..5 at 10.0.0.1:7001 .. 10.0.0.5:7001, durable state
in /var/lib/kvraft. A corollary of `kvraft_robust`. -/
def kvraft_robust_example.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions],
  ∀ (σ₁ σ₂ σ₃ σ₄ σ₅ σc : state) (g : GlobalState),
    (∀ σ ∈ [σ₁, σ₂, σ₃, σ₄, σ₅],
      go!"/var/lib/kvraft" ∈ (fsOf σ).fs.roots.map (·.1) ∧
      ∀ c, (fsOf σ).lookup (joinPath go!"/var/lib/kvraft" [c]) = none) →
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    let addrs := go!"10.0.0.1:7001,10.0.0.2:7001,10.0.0.3:7001,10.0.0.4:7001,10.0.0.5:7001"
    let dir := go!"/var/lib/kvraft"
    Robustness.Robust
      [(kvraftReplicaProgram exampleConfig addrs dir 1, σ₁),
       (kvraftReplicaProgram exampleConfig addrs dir 2, σ₂),
       (kvraftReplicaProgram exampleConfig addrs dir 3, σ₃),
       (kvraftReplicaProgram exampleConfig addrs dir 4, σ₄),
       (kvraftReplicaProgram exampleConfig addrs dir 5, σ₅)]
      [(kvcheckProgram exampleConfig addrs, σc)]
      g (threads := 2 ^ 61 + 1) (bound := 2 ^ 61)

end statement

end kvraft
end EtcdGrove
end Perennial
