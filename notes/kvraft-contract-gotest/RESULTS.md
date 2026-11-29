# Second-tier persistence: discipline test results (2026-11-29)

Test: `/shared/tmp/i64-gotest/discipline_test.go` (package `raft`, copied into the fork's root;
`CGO_ENABLED=0 go test -vet=off -run Discipline .`). Worktrees under `/shared/tmp/i64-gotest/`:
`unfixed-a` = e98d795, `unfixed-b` = d2c16c5, `fixed-a` = 8f8a8e6, `fixed-b` = fab00c0.
Raw outputs are in `out/` (`*.det.txt`: deterministic tests; `*.A.txt`, `*.B.txt`: random search).

## Answer

**On the fixed raft, the second tier caused no split. It does cause a reachable panic.**

- **No split from tier 2 on any revision.** No in-contract discipline split on 8f8a8e6 or fab00c0.
  On the unfixed revisions, every split found in a tier-2 discipline came from a run with unsynced
  commit-only HardStates (kvraft's unsynced commit), and the shortest one of each discipline had
  **0 torn crashes**: it was the tier-1 stale-config bug, reached through that background loss. The
  `kvraft` discipline splits at the same seeds (2905 in pass A). The harness does not count torn
  crashes per split, so I have not checked the longer splits one by one.
- **A panic, on all four revisions (it is independent of the fix).** A node's first Ready raises its
  term from 0 to 1 and carries entry 1@1. If the crash comes between the two writes, the node
  restarts at **term 0 with a log entry of term 1**. When it then rejects a MsgPreVote from a peer
  whose log is behind, it answers with `Term: r.Term` = 0, and `raft.send` panics with "term should
  be set when sending MsgPreVoteResp". The deterministic reproducer is
  `TestDisciplineTier2TermZeroPanic`: torn=true panics on all four revisions, torn=false doesn't.
  The random search hit it in every discipline that loses a term-raising HardState (`torn`,
  `t2-term`, `t2-term+commit`, `t2-only+commit`). The shortest run is fixed-b, seed 4624, 59 steps:
  1. node 1 is leader at term 1, elected by {1,2};
  2. node 3's first Ready is HS{term 1} plus entry [1@1]; it is torn, so the entry is kept and the
     term stays 0;
  3. after the restart, a pre-candidate with an empty log sends MsgPreVote, and node 3 panics.

  This is inside the README contract: nothing of the torn Ready was sent. So it is a raft robustness
  bug, or a README ambiguity: "Entries first, then HardState" allows a durable log term above the
  durable term, and raft assumes it never happens. It needs PreVote on the pre-candidate. It needs a
  node that started at term 0 with its configuration in storage (RawNode with a ConfState snapshot,
  as raft's tests and this repo's examples do). `StartNode`/`Bootstrap` puts the bootstrap entries
  at term 1 for every peer, so a peer is never behind that log; I did not find a path there.
  **It is only a panic, not a split.** When every node starts at durable term 1 (`term1=true`, half
  the seeds), the reject's term is never 0, and no other tier-2 effect showed up.
- **Why there is no split.** A torn tier-2 Ready loses only the latest term or vote increment, and
  that state was never observed: its MsgVoteResp and MsgAppResp were never sent. The durable term
  only grows. A node that later acks the newer leader first raises its term durably. So a node at a
  reverted term is never in a quorum of the newer term, and no leader can be elected at the older
  term in the same configuration. The commit loss that comes with it is tier 1, and the fix covers
  it.
- **The vote-only case** (a Ready that changes the vote, keeps the term, and carries entries) almost
  never arises at random: about 20 torn crashes in 92k runs. So it is built deterministically in
  `TestDisciplineTier2VoteOnly`:
  1. node 3, a deposed leader at term 2 with no vote and no leader, grants node 5's vote;
  2. before node 3's Ready, it appends 2@2 from the term-2 leader;
  3. the Ready is torn, so the vote for 5 is lost.

  2000 random continuations followed (elections, proposals, 25% message loss), with no split on any
  revision.

## Per revision and discipline

Split = an index applied with two different entries. "tier-1 via unsynced commit" means every split was
in an unsynced-commit run, and the shortest had 0 torn crashes (the background commit-only loss, as in
`kvraft`). All columns are
from the random search, A+B (below), except "original scenario".

| discipline | original scenario (5 nodes) | unfixed e98d795 | unfixed d2c16c5 | fixed 8f8a8e6 | fixed fab00c0 |
|---|---|---|---|---|---|
| kvraft (atomic; README-allowed) | no split | 1 split (tier-1 via unsynced commit) | 1 split (same) | 0 | 0 |
| torn (tier 1+2, whole HS lost) | **SPLIT at 4** (and at 5 with termbump) on unfixed; none on fixed | 0 splits; term-0 panic | 1 split (4 torn crashes, n5 with conf changes); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| torn-commit (tier 1 only) | (= torn there; that crash Ready changes no term/vote) | 0 | 0 | 0 | 0 |
| t2-vote (vote lost, commit kept) | n/a | 2 (tier-1 via unsynced commit) | 4 (same) | 0 | 0 |
| t2-vote+commit | n/a | 2 (same) | 5 (same) | 0 | 0 |
| t2-term (term+vote lost, commit kept) | n/a | 4 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| t2-term+commit | n/a | 3 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| t2-only+commit (both) | n/a | 1 (same); term-0 panic | 1 (same); term-0 panic | 0; term-0 panic | 0; term-0 panic |
| CONTROL send-early (outside contract) | n/a | 150 | 155 | 141 | 134 |

The deterministic tests (`TestStorageDiscipline`, all revisions):
- **The original scenario** (kvraft before/after, torn) gives the same result as on the issue: a
  split at index 4 on both unfixed revisions, and none on either fixed one.
- **"termbump" variant:** node 2 takes over at term 2 before node 1's crash Ready. The torn split
  moves to index 5 (node 2 has "y", node 1 has its own empty entry) on unfixed, and there is none on
  fixed. node 1's term was already durable from an entry-less Ready (the heartbeat/probe-reject
  round), so that crash Ready did not change term/vote. A lagging follower always learns a new term
  in an entry-less Ready first. A term-raising Ready with entries needs the follower's log to match
  the new leader's first probe point.

**The shortest tier-1 split on unfixed** (tier-2 discipline, 0 torn crashes) is d2c16c5, seed 2368,
394 steps, 5 nodes with initial voters {1,2,3}:
1. node 1 is leader at term 1 and adds nodes 4 and 5;
2. node 1 crashes before a write and restarts with commit 1 and last index 10: the commit-only
   HardStates were never written;
3. node 3 is leader at term 2 in config {1,3,4};
4. node 1 is also leader at term 2, in its stale config {1,2,3};
5. index 12 is committed as "v19" by node 3 and as "v21" by node 1.

`need non-empty snapshot` panics occurred only on unfixed revisions and in CONTROL, all after
diverging logs or configs, so they are a symptom of a split, not a separate cause.

## How hard I searched

- **The random harness** (`TestDisciplineSearch`) uses RawNodes with a durable disk per node (log
  plus one HardState record), restarted from disk. Every step is drawn at random:
  - Ready processing, for all nodes or a random subset;
  - message delivery: 1–4 messages or the whole queue, with 5% drops and 5% duplicates;
  - partitions;
  - ticks;
  - proposals;
  - conf changes (add, and remove when there are more than 2 voters);
  - campaigns;
  - leadership transfers;
  - background crashes: atomic before or after the write, and between Readys.

  Each run ends with a heal phase of 300 rounds.
- **Varied per seed:** PreVote, CheckQuorum, unsynced commit-only HardStates, background crashes,
  initial term 0 or 1, the torn probability (0.2, 0.5 or 1.0), and at most 1, 2 or 4 torn crashes
  per run.
- **Clusters:** 5 nodes with initial voters {1,2,3} (4 and 5 join through conf changes) or
  {1,..,5}; 3 nodes with {1,2} or {1,2,3}.
- **Pass A:** 5760 seeds × 4 clusters × 600 steps per discipline and revision. **Pass B:** 1440 ×
  4 × 2000 steps. Together that is 28,800 runs per discipline per revision, ~1.0M runs in all.
- **Tier-2 torn crashes taken on fixed:** about 12,300 for t2-term and t2-term+commit each (A+B),
  and about 64k for `torn`. Vote-only crashes, about 20 at random, are why the deterministic
  vote-only test plus its 2000 continuations exists.
- **Calibration:**
  - CONTROL splits in about 0.5% of runs: the search finds double-vote splits.
  - On unfixed, the tier-1 split shows up only about 1 in 3k–10k runs (needs a commit loss above ≥2
    pending conf changes). So random search is weak for conf-change-dependent bugs; "no split" on
    fixed is evidence, not proof.
  - A crash that tears a Ready with term/vote changes never sends that Ready's messages (README step
    2). The control, which does send them, is the only split class on fixed raft.
