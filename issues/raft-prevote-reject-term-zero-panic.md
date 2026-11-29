---
upstream: none
checked: 2026-11-29
links: []
blocks-proof: no
---
# raft: a node that crashes between writing its first `Ready`'s entries and its `HardState` panics when it rejects a pre-vote

A node starting at term 0 whose first `Ready` raises its term to 1 and carries the leader's entry
1@1, and which crashes after writing the entry but before writing the `HardState`, restarts at
term 0 with a log entry of term 1. With PreVote on, when it then rejects a `MsgPreVote` from a
peer whose log is behind, raft panics with "term should be set when sending MsgPreVoteResp": the
rejection carries the node's term, 0. Nothing of the interrupted `Ready` was sent, so the
application followed the README's storage contract throughout.

**Expected:** a node that persisted a `Ready` as the
[README's step 1](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/README.md?plain=1#L117)
allows ("Entries first, then HardState") should restart and keep running whatever point a crash
interrupts that write at; if raft relies on the durable term never being below the term of a durable
log entry, the README should say that the entries and the `HardState` must be written atomically.
So this is a raft bug, or at best an ambiguity in the contract: step 1 allows a durable log term
above the durable term, and raft assumes that never happens.

**Impact:** a crash (process kill or power loss) between the two writes of a node's first
term-raising `Ready` that carries entries, then a pre-candidate with a shorter log. It needs PreVote
on (etcd's default) and a node that starts at term 0 with its configuration already in storage (a
`RawNode` over a `Storage` whose snapshot holds the `ConfState`, as raft's own tests do). A cluster
started through `StartNode` or `RawNode.Bootstrap` puts the bootstrap entries at term 1 on every
peer, so no peer is behind that log and the rejection's term is never 0 there; we found no path
through them, nor through a node joining an existing cluster (its first term-raising `Ready`
answers the leader's probe and carries no entries). The node crashes again on each such pre-vote
until it learns a term from another message. Present in v3.7.0 and `main`.

**Reproduction:** `TestPreVoteRejectAfterCrashBetweenEntriesAndHardState` in
[`issues/raft-prevote-reject-term-zero-panic/prevote_reject_term_zero_test.go`](raft-prevote-reject-term-zero-panic/prevote_reject_term_zero_test.go)
(three `RawNode`s on `MemoryStorage`s with PreVote and voters {1, 2, 3} in storage, each `Ready`
handled as the README describes; node 3's crash keeps the `Ready`'s entry, drops its `HardState`
and sends nothing, and it restarts with `NewRawNode` from its storage), copied into the module root
at etcd-io/raft@ae830f4a15a0 (2026-11-19), go1.26.11 linux/amd64 (also fails at v3.7.0,
b867cf13f6bc, and at the verified fork's fab00c062c52):

```
$ go test . -run '^TestPreVoteRejectAfterCrashBetweenEntriesAndHardState$' -count=1
raft2026/11/29 04:32:57 INFO: newRaft 3 [peers: [1,2,3], term: 0, commit: 0, applied: 0, lastindex: 1, lastterm: 1]
...
raft2026/11/29 04:32:57 INFO: 3 [logterm: 1, index: 1, vote: 0] rejected MsgPreVote from 2 [logterm: 0, index: 0] at term 0
raft2026/11/29 04:32:57 term should be set when sending MsgPreVoteResp
--- FAIL: TestPreVoteRejectAfterCrashBetweenEntriesAndHardState (0.00s)
    prevote_reject_term_zero_test.go:124: node 3 panicked rejecting a MsgPreVote: term should be set when sending MsgPreVoteResp
FAIL
```

With the `HardState` written too, the test passes.

**Cause:** on restart raft takes its term from the stored `HardState`
([`loadState`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/raft.go#L2029-L2036))
and its log from the stored entries, with no check that the term is at least the last entry's. A
`MsgPreVote` for a higher term does not raise the receiver's term, and a rejection
[answers with `r.Term`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/raft.go#L1258-L1261);
[`send`](https://github.com/etcd-io/raft/blob/ae830f4a15a0bdb5f59bb7988e50663e92cc028f/raft.go#L518-L533)
panics on a vote response with term 0, its comment assuming a node's term is never 0 when it
answers a (pre-)vote. Only a node at term 0 reaches it, and only a torn first write leaves a
node at term 0 with a log entry that can make it reject.

## Proof

no: only the second tier of the storage-discipline work (#64: a `Ready`'s entries durable without
its `HardState`) would need it, and that tier is out of scope now; the verified results assume a
`Ready`'s entries and `HardState` persist atomically, which never leaves the durable term below the
log's.

## Fix

Not written. Either document that the entries and the `HardState` of a `Ready` must be persisted
atomically, or make raft tolerate the state: on restart raise the term to the last entry's term
(the term was observed when the entry was accepted, so this loses nothing), or answer a rejected
pre-vote with `m.Term` when `r.Term` is 0.

## Notes

Found by a randomized search over storage disciplines (2026-11-29), with RawNodes on a per-node
durable disk restarted from it, on four revisions of this repository's raft forks: e98d795 and
d2c16c5 (without the stale-config campaign fix), 8f8a8e6 and fab00c0 (with it). The panic appears
on all four, in every discipline that can lose a term-raising `HardState`. Splits found (an index
applied with two different entries; A+B passes, 28,800 runs per discipline per revision):

| discipline | unfixed e98d795 | unfixed d2c16c5 | fixed 8f8a8e6 | fixed fab00c0 |
|---|---|---|---|---|
| kvraft (atomic; README-allowed) | 1 split (tier-1 via unsynced commit) | 1 split (same) | 0 | 0 |
| torn (tier 1+2, whole HardState lost) | 0 splits; term-0 panic | 1 split (4 torn crashes, 5 nodes with conf changes); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| torn-commit (tier 1 only) | 0 | 0 | 0 | 0 |
| t2-vote (vote lost, commit kept) | 2 (tier-1 via unsynced commit) | 4 (same) | 0 | 0 |
| t2-vote+commit | 2 (same) | 5 (same) | 0 | 0 |
| t2-term (term+vote lost, commit kept) | 4 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| t2-term+commit | 3 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| t2-only+commit (both) | 1 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| CONTROL send-early (outside contract) | 150 | 155 | 141 | 134 |

"tier-1 via unsynced commit": every split was in a run with unsynced commit-only `HardState`s, and
the shortest had no torn crash (it is
[`raft-commit-lost-with-entries-kept`](raft-commit-lost-with-entries-kept.md), reached through the
background commit loss); longer splits were not checked one by one. So the second tier caused no
split on any revision, only this panic.

**Caveat:** "no split" on the fixed revisions is evidence, not proof. The search finds the
double-vote splits of the control in about 0.5% of runs, but the conf-change-dependent tier-1 split
on the unfixed revisions only in about 1 in 3k-10k runs, so random search is weak for bugs that need
conf changes; it took about 12,300 tier-2 torn crashes for t2-term and t2-term+commit each on fixed,
about 64k for `torn`, and only about 20 vote-only crashes (hence a deterministic vote-only test with
2000 random continuations, no split on any revision). The harness, its outputs and the per-revision
analysis: `/shared/tmp/i64-gotest/` (`RESULTS.md`, `discipline_test.go`, whose
`TestDisciplineTier2TermZeroPanic` this test is reduced from).
