/- Lean-first (no Rocq counterpart).

# `raft/antithesis`: the top-level robustness result, stated

`raft_antithesis_robust_durable`: the Antithesis harness's top-level result for parity batch B2's
scope (B1's messages and N servers, and durability: restarts and parallel writes; the **Scope**
paragraph below; the plain name is kept for the theorem over Antithesis's whole model,
mit-pdos/etcd-grove#33). It replaces B1's top-level result in place (one driver program:
B2 turns `driver.go`'s scope constants `scopeRestarts` and `scopeParallel` on). An instance of the generic robustness statement
(`Robustness/Statement.lean`, `Robust crashing stable g threads bound`: in every execution of the
machines that may crash and restart and of those that never crash, each a fresh Go process, of
fewer than `bound` steps along which every machine keeps fewer than `threads` threads, no thread is
stuck and none has an unrecovered panic). This file only states it (to audit); the proof is in
`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/TopLevelRobustness.lean`.

**The `fips140` setting** (a premise on the machines' initial state, the plain line before the
conclusion): every process is launched with `GODEBUG`'s `fips140` setting unset or `off`
(`crypto.fips140.godebugFips140`, Perennial's opaque text of the setting). The model has one
`godebugFips140` for all machines, which is the same condition on each of them. Go reads the setting
once, at `crypto/internal/fips140`'s `init` (which the program runs: raft imports `crypto/rand`), and it
cannot change afterwards. Any value other than `on`, `only`, `debug`, `off` or `""` panics there;
`on`, `only` and `debug` turn on FIPS 140-3 mode, which the models do not describe.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.TopLevelDefs
public import Robustness.Statement

@[expose] public section

noncomputable section

set_option pp.fullNames true

set_option linter.unusedSectionVars false

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section closed

attribute [local instance] trivialExts trivialExtsSemantics trivialExtsInterp trivialExts_hasExt trivialExts_hasClock

variable [go_gctx : GoGlobalContext]

/-- **The Antithesis harness never fails** (`Robustness.Robust`, `Robustness/Statement.lean`):
`antithesisProgram` (`examples/raft/antithesis`: the package's initialization, then `Main()`) alone on
one machine that never crashes, a fresh Go process (`Robust`'s premise): in every execution of fewer
than `antStepBound` (`2 ^ 61 - 3`) steps along which fewer than `antThreadBound` (`2 ^ 31 - 5`) threads
are live at once, no thread is stuck and none has an unrecovered panic.

**What it says.** `Main` draws a run's mode within its scope (`DrawMode(MainScope())`) and runs a
cluster of verified raft `RawNode`s in it (`RunCluster`): each node's goroutine starts the node from
its disk, then takes one input at a time (a message, a tick, a proposal, a campaign, a read index, a
leadership transfer, an unreachable report) and drains raft's `Ready`s, reporting each step to one
recorder; in a run with restarts, a restarter kills a random node, at once or at one of its next 1
to 6 reports (so possibly between a write's report and the write), and restarts every node that is
down from what is on its disk; in a run with parallel writes, a leader's `Ready` sends its requests
to append and heartbeats before its write; the network delivers every message from a goroutine of
its own, zero to `MaxDeliveries` times, in any order (a message delivered no time is reported to its
sender as unreachable); a proposer, a campaigner, a reader and a transferer call the client API on random
nodes until the run stops; after `Settle` the run stops. `Main` then runs `check.Run`, a Go
transcription of Antithesis's trace binding `EtcdBinding.tla` (`third_party/etcd-raft-formalized`),
on the recorded stream at the run's constants (`c.CheckConfig()`: `Server`, `InitVoters`,
`Bootstrapped`), and panics unless it answers `ACCEPTED`. No panic therefore means every stream the
harness can record is accepted by `check`. That an accepted stream is a behaviour of `EtcdRaft.tla`
rests on `check` being a faithful transcription of `EtcdBinding.tla` (evidence: the differential
tests against TLC, `notes/antithesis-check-design.md` §7) and on Antithesis's own claim that each
binding step is a sequence of `EtcdRaft` steps (§1).

**Scope.** Batch B2 of `notes/antithesis-parity-design.md` (`driver.go`'s scope constants): B1's
(3 or 5 servers, all voters or (non-voters) 5 servers of which 3 are the initial voters; empty or
bootstrapped logs; PreVote and CheckQuorum drawn per run; read indexes and leadership transfers;
the network may lose or duplicate a message; `MaxInflightMsgs` and `MaxSizePerMsg` drawn from the
simulator's values), and restarts and `-parallel` writes, each drawn per run. Synchronous storage
(`MemoryStorage`, written within the node's `Ready`, or in parallel with the leader's sends).
**Batching, `AsyncStorageWrites` and split writes are STAGED to B2.5** (`scopeBatch`, `scopeAsync`,
`scopeSplit` false; `notes/antithesis-b25-plan.md`): our scope choice for B2, not a limit of
Antithesis's model or binding, which allow all three; nothing is parity with Antithesis until B2.5
covers them. No snapshots or membership changes (B3). The network drops every forwarded proposal
(`Cluster.send`: a follower's `MsgProp` to its leader; mit-pdos/etcd-grove#44: raft's side landed,
the harness's is pending), so the theorem does not cover forwarding.

**Premises.** The `fips140` setting (below), and the package assumptions of the translations
(`antithesis.Assumptions`, which includes `antithesis.check.Assumptions`), trusted.

**Extensions.** `trivialExts` (`[idIssueExt]`, the request ids' issue record, whose one operation
the program never runs), in any initial state: the program touches no file and no network.

**Bounds.** `antStepBound` is the most the proof allows: the run's time receipts bound the indices
raft hands its storage (raft's `readyFits`) and the stream's numbers (`check`'s `numBound`, `2 ^ 61`).
`antThreadBound` comes from the program's `sync.WaitGroup`s: the network's and the nodes'
goroutines are counted in `int32` counters, which panic past `2 ^ 31`. In Go each counter is at
most the live threads (a goroutine that has not called `Done`, or an adder between its `Add(1)` and
its `go`), so `2 ^ 31` would do. The bound is `2 ^ 31 - 5` (B1's was `2 ^ 31`) because of the proof,
not the program: a running node goroutine needs a thread token of its own (it forks the network's
goroutines), so its `nodesWg` slot is lent (`sync.tokJoin`) and the proof charges it twice, once
for its token and once for its slot, for up to 5 node goroutines (the most servers a mode draws).
The bound returns to `2 ^ 31` once Perennial has thread ids separate from thread tokens
(mit-pdos/perennial#716; `notes/perennial-changes.md`, "Thread ids separate from thread tokens").

**Trust.** The Goose translations of the harness, `check`, raft and the standard library; the
package assumptions above; the axioms the proof reaches (`etc/tcb-collections/antithesis.txt`): none
of this repository's since #37 S5 (2026-12-03; `#print axioms` in `Results.lean`: Lean's three). Until then
protobuf-go's `proto` boundary under raft and the raftpb codec registrations `pbEntryC_reg`, `pbMessageC_reg`
with `pbRegistryOk`: the `proto` specs now take the types' proved `PbCodecOk`. -/
def raft_antithesis_robust_durable.spec : Prop :=
  ∀ [lctx : GoLocalContext] [sem : go.Semantics]
    [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
    (σ : state) (g : GlobalState),
    (crypto.fips140.godebugFips140 = go!"" ∨ crypto.fips140.godebugFips140 = go!"off") →
    Robustness.Robust [] [(antithesisProgram, σ)] g (threads := antThreadBound)
      (bound := antStepBound)

end closed
end EtcdGrove
end Perennial

end
