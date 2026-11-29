/- Lean-first (no Rocq counterpart).
# `raft/kvraft/cmd/kvraft-contract`: the top-level robustness theorem in contract mode, stated (2026-11-29, #64 M5)

`kvraft_contract_robust`: kvraft with its replicas in **contract mode** (`kvraft.RunNodeContract`,
`examples/raft/kvraft/nodecontract.go`; `notes/kvraft-contract-design.md`, section 4), as an instance
of the generic robustness statement (`Robustness/Statement.lean`). **Exactly kvraft's statement**
(`KvRaft/Spec/.../kvraft/TopLevelRobustness.lean`, `kvraft_robust.spec`, agreed 2026-11-20:
`notes/kvraft-robust-goal.md`): its premises, extensions (`kvraftExts`: the net extension and the Linux
file extension), bounds, vocabulary (`kvraft.ClusterConfig`, `kvcheckProgram`, `fsOf`) and the client's
program unchanged, with one difference: replica `i + 1` runs `kvraftContractReplicaProgram`
(`RunNodeContract` for `RunNode`). Read kvraft's header for what it says (`Check` panics unless
porcupine answers `Ok`, so "no top-level panic" includes linearizability), its configuration checks
(`RunNodeContract`'s are `RunNode`'s, in the same order), its premises, its extensions' environment
and what it trusts. The definitions are in `KvRaft/Proof/.../kvraft/cmd/kvraft_contract/TopLevelDefs.lean`,
the proof in `KvRaft/Proof/.../kvraft/cmd/kvraft_contract/TopLevelRobustness.lean`.

**The persistence orders it covers.** Contract mode writes the replica's one file (its storage image,
read back at a restart as in kvraft) only as raft's storage contract allows, not only as one atomic
write of its whole storage: per Ready, either one atomic image, or two durable writes in README order
(first the entries with the previous HardState, then the new HardState), each written as a whole
image; a crash between them keeps the entries and loses the HardState. (The first write's commit is
the previous one, raised to the image's snapshot index and log start, and capped at its own:
`entriesHardState`.) At random, a machine crash at any step included:
* **covered**: a `Ready` whose term and vote are unchanged and that installs no snapshot
  (`splitAllowed`), written as those two durable writes (the second only, if it has no entries), with
  a crash possible between them; any `Ready` as the atomic image (always for one that changes the
  term or the vote or installs a snapshot, one time in two otherwise); a commit-only change (a `Ready`
  raft does not require to be synced, `MustSync` false) left unsynced one time in two.
* **not covered** (this storage cannot produce them): a torn entry prefix (a prefix of one `Ready`'s
  entries durable without the rest: each write is a whole image); a term/vote lag (a term or vote
  change torn from its entries: raft's second tier, which a Go test shows can make raft panic at a
  restart; the driver always writes such a `Ready` atomically); the snapshot written apart from the
  hard state. Both the torn entry prefix and the term/vote lag are specs-only
  (`notes/specs-only/ledger.md`, 2026-11-29, #64): the plan's crash laws allow them, and nothing proves
  them.

Safety only, as kvraft's.
-/
module

public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.cmd.kvraft_contract.TopLevelDefs
public import Robustness.Statement
public import Proof.log.NewModel

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace kvraft_contract

open NetFs kvraft

section statement
attribute [local instance] kvraftExts kvraftExtsSemantics kvraftExts_hasNet kvraftExts_hasFs
variable [go_gctx : GoGlobalContext]

/-- **kvraft in contract mode is robust** (see the file header). Replica `i + 1` listens at
`replicas[i].1` and runs `RunNodeContract` on the machine `replicas[i].2`; the client runs on the
machine `σc`. -/
def kvraft_contract_robust.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvcheck.Assumptions]
    [log_sem : log.NewModel],
  ∀ (cl : ClusterConfig) (dir : GoString) (replicas : List (GoString × state)) (σc : state)
    (g : GlobalState),
    (∀ a σ, (a, σ) ∈ replicas →
      dir ∈ (fsOf σ).fs.roots.map (·.1) ∧                 -- dir is an empty root
      ∀ c, (fsOf σ).lookup (joinPath dir [c]) = none) →
    let addrs := List.intercalate go!"," (replicas.map (·.1))
    Robustness.Robust
      (replicas.mapIdx fun i p => (kvraftContractReplicaProgram cl addrs dir (W64 ((i : Int) + 1)), p.2))
      [(kvcheckProgram cl addrs, σc)]
      g (threads := 2 ^ 61 + 1) (bound := 2 ^ 61)

end statement

end kvraft_contract
end EtcdGrove
end Perennial
