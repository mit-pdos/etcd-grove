# #64 packet for Upamanyu: the relaxed `StorageHolds` and `kvraft_contract_robust`

Branch `kvraft-contract/2026-11-29` (mit-pdos/etcd-grove). Approved as the first stage by coordinator-E on #64.

## 1. raft's restart contract, `StorageHolds` (`Proof/go_etcd_io/raft/v3/NodeApiVocab.lean`)

**Today.** At a restart the storage holds the durable state `S` with its stored commit between
`S.wcommit` (the commit of the last batch that wrote entries or a snapshot) and `S.commit`:

    σ.b ≤ σ.commit ∧ uint.nat S.wcommit ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧ ...

**With this change.** The lower bound goes. The stored commit is anywhere from the log's base up to
`S.commit`; everything else is unchanged (term and vote are `S`'s, the log is `S`'s from the stored
base, the snapshot conditions):

    σ.b ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧ ...

`StorageHolds_durContents.law` loses its premise `uint.nat S.wcommit ≤ uint.nat S.commit`.

**Why.** Raft's README (Usage, step 1) has the client write a `Ready`'s entries before its
HardState, atomically only "if persistent storage supports atomic writes". A crash between the two
keeps the entries without the commit that covered them, so the stored commit may lag below
`wcommit`. The bound existed only to rebuild raft's I1 at the restart. Since the upstream fix for
campaigning in a stale configuration after losing the commit index (#63: `hasUnappliedConfChanges`
also refuses two conf entries past `applied`), the proof needs I1 only at a candidate, from that
guard, or at a leader, from I3. The weaker contract is a strengthening of raft's API: every client
that proved the old one proves the new one (KvRaft, Antithesis and the server only lost the conjunct).

**Risk.** This is a premise of `RestartNode`'s AU, so weaker is safer for clients. On the raft side
the new argument is the candidate's guard conjunct. A restart at a low commit with two conf entries
above it is now reachable, and it is safe because such a node never campaigns until it applies the
first entry. Spec texts that changed: `raft.Step` (`HupFact`'s check is `ConfUnapplied`; `PreGuard`
carries the guard's second conjunct) and, through `PreGuard`, `raft.tickElection`. No top-level
statement, axiom, TrustedCode or Results premise changed. The trust base is unchanged.

## 2. The new top-level theorem `kvraft_contract_robust`

In `KvRaft/Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/cmd/kvraft_contract/TopLevelRobustness.lean`
(the program `kvraftContractReplicaProgram`, i.e. kvraft's initialization then `RunNodeContract`, is in
`KvRaft/Proof/.../kvraft/cmd/kvraft_contract/TopLevelDefs.lean`). It is `kvraft_robust.spec`'s text with
`kvraftContractReplicaProgram` for `kvraftReplicaProgram`:

```lean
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
```


**Today.** `kvraft_robust`'s replicas write each `Ready` as one atomic image.

**With this change.** A second program, `RunNodeContract`. Per Ready, either one atomic image, or
two durable writes in README order (first the entries with the previous HardState, then the new
HardState), each written as a whole image; a crash between them keeps the entries and loses the
HardState. The split is chosen at random, only for a `Ready` with no snapshot whose term and vote
are unchanged; a commit-only change is still left unsynced one time in two. `kvraft_robust` is
textually unchanged.

**Not covered** (specs-only per `notes/specs-only/ledger.md`, 2026-11-29): a torn entry prefix; a
term/vote lag, i.e. a term or vote change torn from its entries (raft's second tier). The latter can
make raft panic: a Go test with a first Ready raising the term 0→1 with entry 1@1, torn, then a
rejected MsgPreVote. The driver always writes such a `Ready` atomically. Also not covered: the
snapshot written apart from the HardState.

**Why.** "Verified raft" covered only batch-atomic storage. This exercises the README's ordering
contract as far as tier 1 goes.

**Risk.** The trust base equals `kvraft_robust`'s (no new axiom). The coverage is narrower than the
README's (above). A WAL-like log-file driver would be a follow-up on the same proof.
