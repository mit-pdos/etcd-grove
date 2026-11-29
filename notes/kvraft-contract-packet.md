# #64 packet for Upamanyu: the relaxed `StorageHolds` and `kvraft_robust` over the split write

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

## 2. `kvraft_robust` now verifies the split-write program

No new theorem. `kvraft_robust` (`KvRaft/Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/TopLevelRobustness.lean`)
keeps its name and its statement text, byte for byte; what changed is the program it is about,
`kvraftReplicaProgram` (kvraft's initialization, then `RunNode`), through `Replica.run`'s write
(`examples/raft/kvraft/replica.go`, helpers in `split.go`).

**Today.** `kvraft_robust`'s replicas write each `Ready` as one atomic image.

**With this change.** The split is taken for every Ready with no snapshot whose term and vote are
unchanged: two durable writes of the replica's file in README order, first the entries with the
previous HardState (`persistEntries`; skipped when the Ready has no entries), then the new HardState
(`persist`), each a whole image; a crash between them keeps the entries without the commit that
covered them. A Ready that changes the term or the vote, or installs a snapshot, is written
atomically (one image). There is no random choice between the two (per Ready the split's crash
states contain the atomic image's, so a choice adds nothing). A commit-only change is still written
one time in two. `kvraft_robust` now verifies the split-write program; the always-atomic program is
no longer separately verified. `RunNodeContract`, `kvraft_contract_robust` and its collection are
gone: one driver, one theorem.

**Not covered** (specs-only per `notes/specs-only/ledger.md`, 2026-11-29): a torn entry prefix; a
term/vote change torn from its entries (raft's second tier), which can make raft panic: a Go test
(`contract_test.go`, `TestContractTier2TermZero`) with a first Ready raising the term 0→1 with entry
1@1, torn, then a rejected MsgPreVote. The driver always writes such a `Ready` atomically. Also not
covered: a snapshot written apart from its HardState.

**Why.** "Verified raft" covered only batch-atomic storage. This exercises the README's ordering
contract as far as tier 1 goes, in the one verified driver.

**Risk.** The trust base is unchanged (no new axiom; `kvraft.txt` 0 axioms, 0 sorries). The coverage
is narrower than the README's (above). The same program change reaches `kvraft_udp_robust`
(`RunNodeUDP` runs the same `Replica.run`), whose text is unchanged too. A WAL-like log-file driver
would be a follow-up on the same proof.
