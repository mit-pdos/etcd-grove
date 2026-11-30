# kvraft with no atomic write (#66): design, revised plan, and what landing point A built

This note collects, in the repository, the design of #66 (`/shared/tmp/i66/design.md`, posted on #66 on
2026-11-29), the parts of the revised tier-2 plan (`/shared/tmp/i66/tier2-plan.md`) that change how the durable
side is built, and (section A, at the end) what landing point A actually built and where it departs from both.
Upamanyu's decisions (relayed on #66): fix 2 approved; tier 2 required later (every `Ready`'s entries before its
HardState, no atomic fallback); torn prefixes at whole-entry granularity in scope with no premise; `kvraft_robust`
and `kvraft_udp_robust` keep their names and statement texts.

---

## Part I. The design note (#66 step 2, 2026-11-29)

This is a design note only. Nothing in it is built or proved. It assumes step 1 has landed: in `newRaft`,
after `loadState`, `if lastID.term > r.Term { r.Term, r.Vote = lastID.term, None }`, with `lastID` the
log's last entry id, or the snapshot's when the log is empty. Line numbers are `origin/lean` at
`daeca9ddc9`, the state just after #64 landed. The raft fork is `RAFT_REV` = `fab00c062`.

The coordinator's term-lag investigation files (`raft-termlag-correctness.md`, its harness and its
diffs) were not under `/shared/tmp` when this was written (`find /shared/tmp -maxdepth 4 -iname
'*termlag*'` finds nothing). The Go-level evidence on term lag below therefore comes from #64's
discipline test (`notes/kvraft-contract-gotest/RESULTS.md` on the #64 design branch, summarized on
#64) and from the issue's summary of the investigation.

New evidence for this note, in `/shared/tmp/i66/`:

* `snaporder_test.go` is a Go test, in package `raft`. A lagging follower gets a `MsgSnap` and crashes
  between the separate durable writes of its snapshot Ready, in each of the two orders.
* `commit-raise.diff` is the raft change proposed in section 2 (6 lines).

The test was run on a local clone of the fork at `fab00c062`, with and without the change. It is in
`/shared/tmp/i66-design/raft`, which is not pushed.

### 0. Summary

| question | decision |
|---|---|
| term/vote changes | **Split them, in README order** (entries, then the HardState), as milestones M6–M8, after a go/no-go spike. Splitting a vote change at the same term is cheap and goes in M2. Splitting a term change is the one new safety argument of #66 (section 3). Until M8, the driver writes term-changing Readys atomically, as it does today. |
| snapshot order | **etcd's order** (snapshot, then entries, then HardState), plus **raft fork fix 2**: at restart, raise the commit to the storage's first index − 1. This **needs Upamanyu's approval.** The README order cannot work without weakening raft's log-corruption check (section 2). If he declines fix 2, the fallback is client-side: the snapshot write carries a commit raised to the snapshot index, and raft is not changed. |
| torn entry prefixes | **In scope**, at the granularity of whole entries: the driver writes a Ready's entries in random chunks. The marginal cost is small and **no premise is needed** (section 4). Byte-level torn records, as in a WAL tail, stay out of scope: those would need the per-byte file semantics and a no-collision premise. |
| `StorageHolds` | Three changes: the stored commit is no longer bounded below by the base; the snapshot is bounded by `S.commit` instead of the stored commit; and, in M7, the term and vote may lag `S`'s as step 1's raise allows (section 1). |
| driver | **One image file, written in several durable writes**, each write being a whole image of one prefix of the Ready's effects (section 5). |
| estimate | To landing point A (no atomic write except term-changing Readys): about 4–6.5 h wall clock and 3.5–5.5M tokens. Tier 2 (term changes split): another 6–13 h and 5–11.5M tokens, with high risk. See section 6. |
| statements | `kvraft_robust` and `kvraft_udp_robust` keep their names and their texts; only the program changes. No change found forces a statement-text change (section 7). |

### 1. Raft's restart contract, `StorageHolds`

The definition is in `Proof/go_etcd_io/raft/v3/NodeApiVocab.lean:146`. It is used in the AU of
`Spec/go_etcd_io/raft/v3/RestartNode.lean:121`. The copies in `RaftNoAx/`, `KvRaft/` and `RaftTla/`
are generated: edit the main tree, then rerun `etc/copy-part.py` and `etc/gen-raft-tla.py`.

**Today** (after #64):

```lean
def StorageHolds (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
  σ.b ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ σ.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)
```

**With this change** (the lag disjunct is added only in M7; until then the term/vote conjunct is
today's):

```lean
/-- The term of the stored log's last entry: the base's if the log is empty (raft's `lastEntryID`). -/
def StorContents.lastTerm (σ : StorContents) : w64 :=
  (σ.ents.getLast?.map (·.Term')).getD σ.base.term'

def StorageHolds (S : RaftState) (σ : StorContents) : Prop :=
  uint.Z S.base.index' ≤ uint.Z σ.base.index' ∧
  plogTermAt S.base S.ents σ.base.index' = some σ.base.term' ∧
  σ.ents = S.entsFrom σ.base ∧
  -- the term and vote are `S`'s, or (M7) they lag a log written under a later term, which
  -- `newRaft` raises (step 1): the term to the last entry's, the vote to none
  ((σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote) ∨
   (uint.Z σ.hs.Term' < uint.Z σ.lastTerm ∧ σ.lastTerm = S.term ∧ S.vote = W64 0)) ∧
  -- the stored commit may be below the base (raft raises it to the base: fix 2)
  σ.b ≤ uint.nat S.commit ∧ σ.commit ≤ uint.nat S.commit ∧
  (∀ sv, σ.snap = some sv →
    σ.b ≤ uint.nat sv.Metadata'.Index' ∧ uint.nat sv.Metadata'.Index' ≤ uint.nat S.commit) ∧
  (S.base.index' ≠ σ.base.index' → σ.snap.isSome)
```

The restarted node starts at the commit `max σ.b σ.commit` (call it `σ.rcommit`). Under the first
disjunct its term is `S.term`: raft derives `σ.lastTerm ≤ S.term` from its own durable invariant
(`durPers`: every log term is at most `S.term`), so step 1's raise does nothing there. Under the second
disjunct its term is `σ.lastTerm` and its vote is none. Either way, the restarted node is at `S.term`
with `S.vote`. In `RestartNode`'s premises and post, `σ.commit` becomes `σ.rcommit`: in
`Applied ≤ σ.commit`, in `a ≤ σ.commit` and in `γ.bootLen ≤ σ.commit`.

**Why.**

* *The commit below the base.* In etcd's order, the snapshot is durable before the HardState that
  covers it. A crash between the two writes leaves the snapshot with the previous HardState, whose
  commit is below the snapshot's index. Fix 2 has raft raise the commit to the storage's first
  index − 1, and the bound `σ.b ≤ σ.commit` moves to the ghost state (`σ.b ≤ S.commit`). That bound
  holds because a storage's base is a snapshot of committed entries or a compaction at or below the
  applied index.
* *The snapshot bounded by `S.commit`, not by the stored commit.* A snapshot created at the applied
  index can be durable while the HardState that committed that index is not. This happens with a
  commit-only Ready left unsynced, or when the snapshotter writes the image between two writes of a
  Ready. Raft never reads the snapshot at a restart; it only sends it to followers. The snapshot is
  committed in the ghost state (applied ≤ `S.commit`). This conjunct must be checked in M2 against
  `RestartNode`'s proof (risk 4).
* *The term and vote lagging* (M7). Raft's README orders the entries before the HardState. A crash
  between the two keeps a log written under a later term than the stored term. Step 1 makes raft
  raise the term. The vote is lost, but it was never sent (README step 2).

**Risk.** This is a premise of `RestartNode`'s AU, so a weaker `StorageHolds` is easier for clients to
prove. The existing clients (KvRaft, Antithesis, the server's `InvWal`) prove the first disjunct
exactly as they prove today's conjuncts. Their edits are mechanical: the conjunct `σ.b ≤ σ.commit`
becomes `σ.b ≤ S.commit`, which follows from today's `σ.b ≤ σ.commit ≤ S.commit`. On the raft side,
the new reasoning is the half-entered durable state (below). The lag disjunct carries all of
Tier 2's risk, and lands only with M7.

**The raft-side invariant changes it forces.**

1. **The batch enter is split** (`Protocol/RaftState.lean:61`, `RaftState.next`). It becomes:
   * `RaftState.logNext S snap es k`: the snapshot (if any) installed, with the commit raised to its
     index; the first `k` entries appended; the term raised to the last term and the vote dropped if
     the raise moves the term (M7 only; before M7 a batch that changes the term is entered whole);
   * `RaftState.next` as today.

   The durable ghost (`ownDurGhost`, `Protocol/GhostState.lean`) may then stand at `logNext` of the
   queue's head batch.
2. **The slot queue gains a half-entered state.** `SlotEnt` (`GhostState.lean:3050`: `free | queued |
   entered`) gets `half (b : RaftBatch) (k : Nat)`. `SlotOk` and the queue lemmas learn it. New laws:
   * `raft_enter_half` (head queued or half, to half at a larger `k`), with its crash variant;
   * `raft_enter`/`raft_crash_enter` from half.

   **The batch's promises (acks, votes, campaigns) are minted only at the full enter**, where the
   HardState write makes them durable, and before any of the batch's messages is sent. The half state
   mints nothing.
3. **`durPers` of a half state** (`GhostState.lean:2991`). When the batch keeps the term (M2), it
   follows from the full state's ingredients, as listed here:
   * the vote histories are unchanged, since the batch's vote is not minted;
   * the acks' histories over the shorter log use the divergence disjunct of `hist`
     (`Protocol/Ghost.lean:3561`) above the first new index, as the full batch's proof already does;
   * `ackAgree` is still needed only for acks of the current term, which are at or below the first
     new index;
   * the commit certificate after a snapshot comes from `snapshotValid`.

   When the batch raises the term (M7), this fails; section 3 gives the counterexample.
4. **`raft_restart`** (`Protocol/Enter.lean:1493`) takes the commit `σ.rcommit`. It also covers the lag
   disjunct (M7). The restart's PState is unchanged (`restartP S b c`), because `S.term` and `S.vote`
   are already the raised ones.
5. **The proofs of `newRaft` and `RestartNode`** gain the commit raise (fix 2), and step 1's raise.
   Under the first disjunct, the raise is a no-op lemma.

### 2. Snapshots: the order, and what raft needs

A Ready carrying a snapshot has a HardState whose commit is at least the snapshot's index
(`raftLog.restore` sets `committed` to it, `log.go:466`). It may also carry entries above that index,
appended after the restore. `MemoryStorage.ApplySnapshot` (`storage.go:218`) drops every entry. At a
restart, `newLog` sets `committed` to `FirstIndex()-1`, which is the snapshot's index or the compaction
point. `loadState` (`raft.go:2051`) panics unless `committed ≤ hs.Commit ≤ lastIndex`.

**etcd's order: snapshot, entries, HardState** (`server/etcdserver/raft.go:265-277`: `SaveSnap` before
`Save(HardState, Entries)`). A crash after the snapshot leaves the snapshot with the previous
HardState, whose commit is below the snapshot's index. **The restart panics.** Measured:

```
etcd:   crash: durable snap 6, hs commit 1, log last 6; restart PANICS: 3 state.commit 1 is out of range [6, 6]
```

etcd itself never reaches this panic: at recovery, `wal.ValidSnapshotEntries` (`wal.go:857-940`)
ignores every snapshot above the WAL's last HardState commit, and recovers from an older snapshot.
That only works because etcd keeps the older snapshot, and keeps the WAL from it, until the HardState
is synced. A storage that applies a snapshot in place, as `MemoryStorage` does and as kvraft's image
does, has nothing older to fall back on. The order itself has no gap: the entries go above the
snapshot.

**The README's order: entries, HardState, snapshot** (README "Usage", step 1: "Entries first, then
HardState and Snapshot"). It fails in two ways:

* The Ready's entries start above the snapshot's index, while the stored log ends below it. Writing
  them first leaves a gap: `MemoryStorage.Append` refuses it ("missing log entry"), and kvraft's
  `openStorage` rejects a non-contiguous log.
* A crash after the HardState and before the snapshot stores a commit above the stored log. **The
  restart panics**, with fix 2 as well as without it:

  ```
  readme: crash: durable snap 0, hs commit 6, log last 1; restart PANICS: 3 state.commit 6 is out of range [0, 1]
  ```

  Making this restart work would need raft to *lower* the commit to the last index. That defeats
  the check etcd relies on to detect a lost or truncated log ("tocommit … out of range … Was the raft
  log corrupted, truncated, or lost?"). The storage would also have to drop the entries past the gap.

**Decision: etcd's order, with fix 2 (needs Upamanyu's approval).** The fork change is in `newRaft`,
before `loadState` (`/shared/tmp/i66/commit-raise.diff`):

```go
	if !IsEmptyHardState(hs) {
		// The durable commit may be below the storage's snapshot (or compaction point): the
		// snapshot was written before the HardState that covers it, and that HardState was lost.
		// Every entry up to the snapshot is committed, so its index is a sound commit index.
		if hs.GetCommit() < raftlog.committed {
			hs = &pb.HardState{Term: new(hs.GetTerm()), Vote: new(hs.GetVote()), Commit: new(raftlog.committed)}
		}
		r.loadState(hs)
	}
```

Evidence:

* **Code reading.** `raftlog.committed` is `FirstIndex()-1` at that point. A storage's first index − 1
  is a snapshot index (installed from a leader, which only sends committed state, or created by the
  application at an applied index) or a compaction point (at or below the applied index). Both are
  committed. Raising the commit to a committed index is sound: #64 established that any commit from
  the base to the true commit is a sound commit index after a restart, and the commit is only ever a
  lower bound. The change only affects restarts that panic today, so no existing behaviour changes.
* **The Go test.** With the change, the etcd-order crash restarts at commit 6. Once the leader is told
  the snapshot failed, node 3 catches up and agrees with the leader at the new commit:

  ```
  etcd: ... restart ok: commit 6 term 1; then: leader commit 7, node 3 commit 7, terms at 7: 1/1
  ```

* **Raft's suite** (`go test ./...`) passes with the change. It also passes with the scratch test
  included.
* The regression test for the fork is the `etcd` case of `TestSnapshotWriteOrder`, made to assert.

If the snapshot Ready also raises the term, a crash after the snapshot also lags the term. Step 1's
fallback to the snapshot's id handles that (`lastEntryID` is the snapshot's when the log is empty), and
the proof of that case belongs to Tier 2 (M7).

**The fallback if Upamanyu declines fix 2.** The snapshot's write holds the previous HardState with
its commit raised to the snapshot's index, which is what #64's `entriesHardState` already does for the
compaction point (`split.go`). Raft is unchanged, and `StorageHolds` keeps `σ.b ≤ σ.commit`. The cost
is the same. The drawback: the storage then holds a HardState that raft never emitted, and kvraft no
longer exercises the state etcd's layout produces.

**A documentation finding.** For a Ready with a snapshot, the README's documented order (entries,
HardState, snapshot) leads to a restart panic on a crash between the writes, as the `readme` case of
the test shows. This was found while writing this design and is reported to the coordinator. It is
not yet recorded in `issues/`.

### 3. Term and vote changes

**A vote change at the same term goes in M2.** The half state keeps the previous vote (none), and the
batch's vote is minted at the HardState write. After a crash, the node may vote again in that term,
for anyone. That is safe because the lost vote was never sent. This is the existing argument, with
the same bounds.

**A term change is Tier 2: a new safety argument, gated by a spike (M6).** The Go side is sound with
step 1:

* #64's discipline test found no split on the fixed raft in any tier-2 variant;
* the only failure was the term-0 pre-vote panic, which step 1 removes;
* the investigation reported 0 panics and 0 violations in 120,000 runs with the raise.

The proof side is not a re-plumbing. In the lagging half state, `durPers`'s bounds are taken at the
lower durable term, and they fail. Here is a concrete case:

* a follower at term 3 has acked entry `j` of leader 3;
* in one Ready, it learns term 5 from leader 5's `MsgApp`, whose entries overwrite `j`;
* that `MsgApp` was cut by size, so it carries only entries of term 2;
* the Ready is torn: the entries are durable and the HardState is lost.

The restart is at term 3: step 1's raise does nothing, because the last term is 2. The durable log no
longer holds leader 3's `j`. `durPers` requires `ackAgree` for an ack of the current term (3) above the
commit, and that fails. So does `hist` at the bound `bndD S` (term 3): the divergence witness needs
leader 5's log, which is not admissible below that bound.

Real raft is safe in this state, but by a global argument: `j` cannot be committed in term 3, because
leader 5's log conflicts with it, and leader completeness for term 5 holds through the voters of term
5, none of which is this node. The proof would need:

* a ghost "log ceiling" in `durPers`, bounding the histories by the highest term under which the log
  was written;
* a version of `hist` whose consumers can use that ceiling. These are the vote, the ack, the campaign
  and the commit certificate (a snapshot committed at a term above the lagging term has the same
  problem);
* the lemma that makes this non-circular: an ack whose entry was overwritten by a higher term's
  leader can never count toward a commit.

This is #64 §6's "Tier 2", now with step 1's raise defining the lagging state exactly, so that
`StorageHolds`' second disjunct is precise.

**The alternative order, for the record.** The driver could avoid term lag altogether, with no atomic
write, by writing the new term and vote (with the previous commit) *before* the entries of a
term-raising Ready. It is not recommended:

* it leaves step 1 unexercised;
* it departs from the README;
* within one Ready, an ack at the old term can precede the vote at the new one (an `MsgApp` from
  leader 3, then a `MsgVote` at 5). Minting the vote first breaks `EvSorted`
  (`Protocol/Ghost.lean:659`), which is its own unproven argument.

If the M6 spike fails, the honest fallback is today's: term-raising Readys are written atomically, and
the docstrings say so.

### 4. Torn entry prefixes

**In scope, at the granularity of whole entries.** The driver writes a Ready's entries in a random
number of chunks, `1 ≤ c ≤ len`, with random cut points. Each write is the whole image with the first
`k` entries. A crash after chunk `k` keeps `P.log[..firstNew) ++ es[..k]`. The README allows this
state (a log append that survives in part). It is also what etcd's WAL leaves after a crash, once
recovery has truncated the torn record at the tail.

**Cost.** On the raft side it is the `k` of `logNext`/`half`, which M2 builds anyway for the snapshot
half; the prefix adds the case where `k` is less than the batch's length. In a batch that keeps the
term, `durPers` of the prefix state holds by the same three facts as in section 1, item 3:

* the acks of the previous state above `firstNew` are covered by the divergence witness between the
  acked leader's log and the leader's log of this batch, which the full batch's proof already
  provides;
* the acks at the current term are at or below `firstNew − 1`, because the same term's leader never
  overwrites acked entries;
* the batch's own acks are not minted.

In a batch that raises the term, the prefix is Tier 2's lagging state, with a lower last term. That
adds nothing to M7.

On the file side there is **no premise**. Every write is a `durable.Write` of a whole image, which is
atomic and durable on return and already proved over `fsExt`. #64 estimated a no-collision premise for
byte-level torn records (the WAL proof's `NoCollisionFrom`), and that premise does not arise here.

Byte-level torn records (a WAL-like log file, appended without being replaced) stay out of scope. They
would need the per-byte crash rule (`examples/osfs/semantics/data_crash_candidates.go`) and that
premise, which would come to Upamanyu. Raft sees the same states from them as from whole-entry
prefixes, so the extra cost would buy decoder coverage, not raft coverage.

### 5. The driver

**One image file, several durable writes.** Per Ready that must be written (as today:
`MustSync`, or a commit-only change one time in two), the writes are, in order:

1. if the Ready has a snapshot: the image with the snapshot installed and no entries above it, with
   **the previous HardState unchanged**;
2. the entries, in `c` chunks: the image cut at `firstNew − 1 + k`, still with the previous HardState.
   There is no chunk when the Ready has no entries;
3. the image with the Ready's HardState (today's `persist`).

Messages go out after write 3, except that the leader may still send first, as today
(`readyLeaderMsgs`).

`splitAllowed` (`split.go`) becomes "the term is unchanged" until M8, and is removed at M8. Every
intermediate image is computed under `dmu`, from the storage's current image, as `persistEntries`
does today: a snapshot or compaction made by the snapshotter since the Ready is then included. The cut
point never falls below the image's base, because compaction stays at or below the applied index,
which is below `firstNew`. `encodeWith` gains the cut. `entriesHardState`'s commit raise goes away
under fix 2, since the previous HardState is written unchanged. With fix 2, `openStorage`
(`storage.go:352`) drops its check `commit < prev`. The snapshotter's own writes stay whole images of
the current storage. They are not writes of a Ready, and each one is a crash state that one of the
Ready's writes could also produce.

**Why one file.** Each `durable.Write` is atomic and durable on return, and the writes are issued one
after another, so the crash states of a sequence of writes are exactly its prefixes. Separate files
written in the same sequence give the same states. They would add a combining step at recovery, a
sequence number, and the bug #64 hit (a snapshot above the durable commit refused at recovery), and
they give raft no new state. The one-file shape reuses:

* `openStorage` (minus one check);
* the file invariant;
* #64's proof of two consecutive persists, generalized to `n` persists, each entering a half state
  or moving no durable state.

**Go tests.** These extend `contract_test.go`:

* crash injection at every write;
* the snapshot-order scenario (the `etcd` case of the test above), with the driver;
* the term-0 pre-vote scenario, kept as a regression test: it takes the atomic branch until M8, and
  the split branch with step 1 after M8.

### 6. Milestones and estimate

Calibration comes from the actuals of #63 and #64 (`/shared/tmp/i63-measure.md`,
`/shared/tmp/i64-measure.md`, the #64 thread):

* #63 (fork fix, pins, one new loop proof, one-line adaptations): about 40 min wall clock, with one
  161k-token subagent plus the lead.
* #64: the design estimated 11.5 agent-days. The actuals were about 19 min of design, about 75 min of
  proof (M1–M6), and one revision. Total about 2.15M tokens: design 272k, Go test 191k, `issues/` 86k,
  lead 548k, 4 subagents about 800k, the revision about 250k.
* Full VM builds took 15 s to 25 min (the `GhostState` cone is 6.2k modules); gates took 4–12 min.

For re-plumbing work, one "agent-day" of the #64 design was about 7–10 min of wall clock. No actual
calibrates new-argument work (Tier 2), so its range is wide.

| milestone | content | wall clock | tokens |
|---|---|---|---|
| M1 | Fix 2 on both forks (`RAFT_REV`, `RAFT_NOAX_REV`), with its regression test, after Upamanyu's approval; pins together with step 1's; retranslation; `newRaft`/`RestartNode` proofs for both raises (step 1's as a no-op under today's contract) | 40–60 min | 0.4–0.6M |
| M2 | Raft's durable side for batches that keep the term: `logNext`, `SlotEnt.half`, the half enter laws and their crash variants, `durPers` of half states (snapshot half, entry prefix, vote change at the same term), `StorageHolds` without the lag disjunct, `raft_restart` at `σ.rcommit` | 1.5–2.5 h | 1.5–2.5M |
| M3 | The clients of the new `StorageHolds` (KvRaft, Antithesis, the server's `InvWal`), copies regenerated, interfaces, the SpecPlan ledger entry | 0.5–1 h | 0.3–0.6M |
| M4 | The Go driver (section 5), its Go tests, retranslation of `kvraft` | 30–45 min | 0.2–0.4M |
| M5 | The driver's proof: the `n`-write persist, the snapshot write, the chunk loop; `kvraft_robust`/`kvraft_udp_robust` re-proved; full gates; the packet for Upamanyu (the `StorageHolds` text, the coverage) | 1–2 h | 1–1.5M |
| **A** | **Landing point.** No atomic write except Readys that raise the term. Torn prefixes and the snapshot split are covered. | **4–6.5 h** | **3.5–5.5M** |
| M6 | Tier 2 spike, go/no-go: at the model level only, `durPers` with a log ceiling for the lagging half state, plus the "an overwritten ack never counts" lemma, against the vote and commit consumers. Upamanyu decides on M7 after it. | 1–2 h | 0.5–1M |
| M7 | Tier 2: the lag disjunct of `StorageHolds`; the ceiling through `durPers`, `hist`, `ackAgree` and the commit certificate and their readers; the restart from a lagging state; the snapshot Ready that raises the term | 4–10 h | 4–10M |
| M8 | The driver drops the term fallback (`splitAllowed` removed), proof, docstrings, gates, notes, `issues/` updates | 0.5–1 h | 0.3–0.5M |
| **B** | **Landing point.** No atomic write at all. | **+6–13 h** | **+5–11.5M** |

**Risks.**

1. **M7's argument may not close locally.** `hist` is part of the commit argument, so using leader
   completeness inside it may be circular. That is why M6 is a spike with a decision point.
2. **The half slot state** touches every queue lemma (`SlotOk`, `slotBody`, `raft_crash_enterQ`), in
   the 6.2k-module cone. Expect 3–4 full VM builds in M2.
3. **Minting the promises at the full enter only** must cover the leader's send-first path, whose
   messages leave before the writes. Today these carry no promise (`readyLeaderMsgs`); this has to be
   confirmed in M2.
4. **The snapshot conjunct moving to `S.commit`** may be read by `RestartNode`'s proof in terms of the
   stored commit. If so, keep `sv.Index ≤ σ.rcommit`, and have the driver never write a snapshot above
   the previous HardState's commit. That holds in kvraft (snapshots at the applied index, which is at
   most the previous commit).
5. **Step 1's raise, inlined as specified, fails raft's `TestCommit` and `TestFastLogRejection`**
   (observed here: their fixtures store a HardState term below the log's terms). Fix 2 alone passes
   the suite. Step 1's agent will meet this, and it may change the exact text step 1 lands.

### 7. Statements

`kvraft_robust` and `kvraft_udp_robust` keep their names and their statement texts. The program they
verify (`Replica.run`'s writes) changes, and so do their docstrings, which list the persistence orders
covered at A and at B. Nothing found here forces a statement-text change:

* `StorageHolds`, `RestartNode` and `raft_restart` are raft-internal, or premises of raft's specs, and
  appear in no top-level statement;
* the fork fixes change `Code/`, not statements;
* kvraft's `TopLevelDefs` names `RunNode`, unchanged.

Spec texts that do change:

* `Spec/go_etcd_io/raft/v3/RestartNode.lean`: `σ.rcommit` in three premises, and the post's
  `nodeDriver` hard state;
* the `newRaft` spec;
* `interface/` diffs for `etc/api/raft.txt`'s modules.

SpecPlan's WAL crash law (`SpecPlan/Spec/go_etcd_io/etcd/server/v3/storage/wal/Api.lean`) already
claims the prefix and term-lag cases. The 2026-11-29 ledger entry that marks them specs-only shrinks
at A (prefixes proved) and goes at B.

### 8. For Upamanyu

1. **Fix 2** (raise the commit to the storage's first index − 1 at restart), on both forks: approve,
   or take the client-side fallback.
2. **Tier 2** (term changes split): proceed to M7 after the M6 spike, or stop at A, with term-raising
   Readys written atomically and stated as such.
3. **Torn prefixes** at whole-entry granularity, with no premise: confirm that they are in scope, and
   that byte-level torn records are out.
4. The README-order panic for a snapshot Ready (section 2): whether to record it in `issues/`, as a
   documentation bug with the test.


---

## Part II. From the revised tier-2 plan (2026-11-29)

### 0. Answers in brief

* **The invariant** is `durPers γ id S E` (`Protocol/GhostState.lean:2991`), taken at the ghost durable
  state `S`. `raft_restart` (`Protocol/Enter.lean:1493`) turns it into the restarted node's volatile
  invariant at `restartP S b c` (`Enter.lean:311`), whose term and vote are `S.term` and `S.vote`. So
  `S.term` is not "the stored HardState's term". It is **the term the node restarts at**, and every
  clause about the log is stated relative to it. The clauses about the log are:
  - the log's terms are at most `S.term` (`:2998`);
  - every ack's history holds in the durable full log, at the bound `bndD S kd` (`:3004`);
  - every ack of `S.term` above the commit agrees with the log (`ackAgree`, `:3006-3007`).

  The volatile invariant has the same three clauses at the in-memory state: `TermsLe` (`:592`),
  `histsOk` at `bnd s kl` (`:644`), and `acksOk` (`:558`).
* **Restating durPers is not needed. Restating `StorageHolds` is.** Step 1 makes the restart term
  `max(stored term, lastTerm(durable log))`, with vote None when the raise fires. So the restated
  invariant is: *the crash state is paired with `S` = (that term, that vote, the durable log, the
  commit), and durPers holds at that `S` as it is stated today.* That is exactly the design's lag
  disjunct of `StorageHolds`. The consumers of durPers (the restart, and through it the vote, the
  heartbeat commit and LC) change in nothing.
* **The 3 → 5 example.** It breaks two clauses as stated, both at `S.term = 3`:
  - `ackAgree` for the ack (3, j) (`:3006-3007`);
  - `hist` of (3, j) at `bndD S kd ≤ 4` (`:3004`).

  Restating the clauses in terms of the log state does not help: the log's last term is 2, so the
  restart term is 3 whatever the restatement. But **the example is unreachable in raft.** A leader
  `L'` sends a node a MsgApp or MsgSnap with no entry of term `L'` only after that node has sent it a
  message at term `L'`, and that message left only after a HardState of term ≥ `L'` was durable
  (section 2.3). The proof has to know this, and today nothing carries it. It needs **one new
  message fact, leader-side and non-circular** (section 2.4): no ghost log ceiling, and no lemma
  about overwritten acks.
* **#67's order** (term and vote first, then the entries) puts the term *ahead of* the log. durPers
  holds there by the full batch's own bound, and needs neither step 1 nor the message fact. It needs
  one relaxation: a **pending vote** (section 3). Both orders go through one staged `Henter` over
  write points `(k, hs)` (section 3).
* **The WAL power-loss state** (entry records kept, state record lost) is the `(k, hs = false)`
  point of the #66 order: the same restated invariant, with the same message fact. It covers raft's
  side of `etcd_safe` with crashes. Byte-level torn records stay the WAL proof's own premise (section
  4).
* **Estimate:** about 7–12 h of wall clock and 6–11M tokens after landing point A, for both #66 tier 2
  and #67's raft side (section 5). The risk is engineering in the `stepLeader` cone, not an argument
  that might not close.

### 3. One staged enter for both orders (#66 and #67)

### 3.1 Write points

Replace `RawNode.Ready.form`'s one-shot `Henter` (`RawNodeAbsSpecs.lean:549-552`, from `rs.dur` to
`readyDurable rs.dur (phsNext rs.phs h) L es`) with a law indexed by a **write point**:

* `wp = (snap : Bool, k : Nat ≤ es.length, tv : Bool)`;
* the commit part needs no point of its own, since `StorageHolds` already allows `σ.commit ≤ S.commit`
  (#64).

The client calls it once per durable write, along any path that is monotone in all three components.
Two examples:

* #66 / etcd's WAL: `(snap) → (k₁) → … → (len) → (len, tv)`;
* #67's `Split`: `(tv) → (len, tv)` (and its commit part needs no call).

```lean
"Henter" ∷ (∀ wp wp', ⌜wp ≤ wp' ∧ wpOk L es wp'⌝ -∗ ∀ E q', ⌜↑(raftN γ) ⊆ E⌝ -∗ notCrashed -∗
   readyStage γ id g rs.dur h L es wp ∗ ownDurGhost γ id (durAt rs.dur h L es wp) ∗ genView γ id x q' g
   ={E}=∗ notCrashed ∗ readyStage … wp' ∗ ownDurGhost γ id (durAt rs.dur h L es wp') ∗ genView … ∗
   (⌜wp' = full⌝ -∗ slotFree γ id g ∗ durFrags γ id W ∗ [∗list] q ∈ ms, isRaftMsg γ id q.st))
```

`readyStage` is the slot entry `SlotEnt.half b wp` (the design's `half b k`, with `wp` in place of
`k`). It is created by `Ready` at `wp = (false, 0, false)`, where `durAt … = rs.dur`.
`durAt rs.dur h L es wp` (`Protocol/RaftState.lean`, next to `RaftState.next`) is:

| `wp` | term | vote | log | promises minted |
|---|---|---|---|---|
| `tv = false` (#66, WAL power loss) | `max(T₀, lastTerm F_k)`, using `T₀` where the design wrote the stored term (the ghost term already is the effective one) | `V₀`, or 0 if raised | `F_k` (with the snapshot if `snap`) | none |
| `tv = true`, `k < len` (#67) | `T₁` | `V₁` | `F_k` | none; the batch's vote and campaign are **pending** (3.2) |
| `tv = true`, `k = len` | `readyDurable …` (today's) | | | all, in order |

`StorageHolds`: the `tv = true` rows meet today's first disjunct (term and vote are `h`'s; the commit
is relaxed). The `tv = false` rows meet the lag disjunct. **No other change**, as `/shared/tmp/i67-step0.md`
found for #67.

### 3.2 #67's row: term ahead of the log, and the pending vote

At `(tv, k < len)`:

* The log terms are ≤ `T₁` (in-memory `TermsLe`).
* `hist` of each `E₀` ack over `F_k` holds at the batch's own bound `bnd s kl = B_full`. The
  divergence witness can be the writer `L' ≤ T₁`, so **neither step 1 nor F1–F4 is needed**. `kd`
  is the batch's `kl`.
* `ackAgree` at `T₁`: the acks of `T₁` are not minted, so the clause is vacuous. If `T₁ = T₀`, M2's
  argument applies.

The one problem is the vote. `VoteHistOkD` requires `E.voted !! T₁ = some V₁` once `V₁` is durable.
But the batch's vote cannot be minted at this point if an ack of an older term precedes it in the
batch's promises `πc`. For example, a MsgApp from leader 3, then a MsgVote at 5, both in one Ready.
That ack's entries are not durable, so its `hist` fails. Minting the vote alone and the ack later
breaks `EvSorted` (`Ghost.lean:659`), which is what `ev_pair` needs.

Fix: **a pending vote.**

* Relax `VoteHistOkD` (`:2963`) to "`voted !! S.term` is `S.vote`'s, or none with `S.vote ≠ 0` and a
  **pending vote** `pendVoteD γ id S` in durPers". The pending vote holds the vote's (and a
  candidate's campaign's) `promJust`, computed at the cut. Persistent facts only: `isCamp` and the
  up-to-date check, `vlogsOk` over the vote-time log.
* The full enter (`(len, tv)`) mints everything in order, as today.
* `raft_restart` from a pending state mints the vote and campaign alone (`mint_one`), before it
  builds `restartP`. It drops the lost acks, which are never minted and were never sent. Their
  events are never appended, so `EvSorted` holds.

The vote's `voteEv` then quantifies only over the acks that were minted, which is fewer obligations.
`klOkD` with `S.vote ≠ 0` has no `id ∉ q` obligation. Pre-votes are not promises.

The alternative is #67's "Option (B)", a premise "no ack before a vote in this Ready". It is a
premise on raft's API that real Readys violate, so it is not recommended.

### 3.3 What the staged law costs the clients

* kvraft: one `Henter` call per write.
* Antithesis: one call per part (it drops `γ.mode.Split' = W64 0`, `DrainB2Sync.lean:149` and the
  others listed in i67-step0).
* The server's `InvWal`: today's single call becomes a path.

The crash side is the existing `raft_crash_enter`/`raft_crash_enterQ`, generalized from `queued` to
`half b wp`.

### 5. Revised plan (replaces the design's M6–M8)

Prerequisites, done or at A:

* step 1 and fix 2 on both forks (M1);
* M2 (`logNext`, `SlotEnt.half`, durPers of same-term cuts);
* M3–M5 (clients, driver, landing point A).

**There is no spike and no stop-at-A option.** Calibration is as in the design's §6: one re-plumbing
"agent-day" ≈ 7–10 min; #64's actuals; VM builds of 15 s to 25 min in the `GhostState` cone; gates
of 4–12 min.

| | content (Lean names) | wall clock | tokens |
|---|---|---|---|
| **S0** (shared with #67) | The staged enter. Write points `WP`, `durAt` (`RaftState.lean`, which generalizes `logNext`), `SlotEnt.half b wp`, and the generalized `raft_enter_core`/`raft_crash_enter(Q)` from half. `RawNode.Ready.form`'s `Henter` staged (`RawNodeAbsSpecs.lean`, its `Ready` proof), and the `NodeApiVocab` `readyDurable` wrappers. The pending vote: `VoteHistOkD` relaxed, `pendVoteD` in `durPers`, `raft_restart` minting it, `cut_durPers` producing it. durPers of the `tv = true` rows. `StorageHolds`' lag disjunct, and `RestartNode`/`newRaft` with step 1's raise lemma. Interfaces, copies (`copy-part.py`, `gen-raft-tla.py`), the SpecPlan ledger entry. | 2.5–4 h | 2.5–4M |
| **T1** | #66's `tv = false` rows that truncate: F4 (the volatile divergence clause and the previous batch's state), and `durPers_cut` (the table of 1.3, with the (a)/(b) witnesses via `full_match`/`logRecs_agree`, `hist_keep`, `hist_mono`, `ackAgree_term`, and the auth-vs-`isWin` lemma for `klOkD`). Proved first against F3 as a hypothesis, so it is checked before T2's cone work. | 1.5–2.5 h | 1.5–2.5M |
| **T2** | The message fact. F1: the trivial ack minted with a rejection, `isMessage .appResp`'s reject branch, the follower's reject paths. F2: the leader's per-peer ghost companion of `PrvalsOk`, through `reset`, `stepLeader`'s MsgAppResp/MsgSnapStatus/MsgUnreachable arms, `initProgressM`. F3: `isMessage .app/.snap`'s new disjunct, `maybeSendAppend`, `maybeSendSnapshot`. Its uses in `handleAppendEntries`/`restore` for F4. | 2–3.5 h | 1.5–3M |
| **T3** | The driver writes every Ready in the #66 order (`splitAllowed` removed); its proof; `kvraft_robust`/`kvraft_udp_robust` re-proved, statements unchanged, docstrings updated; gates; notes; `issues/` updates. #67's Antithesis drain over the staged `Henter` is #67's own work, not counted here. | 0.75–1.5 h | 0.4–0.8M |
| **B** | **Landing point. No atomic write at all; both orders accepted by raft's API.** | **+6.75–11.5 h** | **+5.9–10.3M** |

Compared with the design (+6–13 h, 5–11.5M, high risk): about the same work, but with no argument
left open, and with #67's raft side included.

**Risks.**

1. **T2's cone.** F2 touches `stepLeader` (its `Rest` proofs) and `maybeSendAppend`, which are among
   the longest proofs. F3 changes `isMessage`, which every message proof unfolds, and rebuilds the
   `GhostState` cone (expect 3–4 full VM builds). Mitigation: F3 as an extra conjunct, `True` on
   every branch but `.app`/`.snap`, read only by F4.
2. **F4 needs the previous batch's state in the volatile half** (2.4). If threading it through
   `ownRaftGhost` is too costly, there is a fallback: carry it in the slot's last queued batch, and
   read it at the truncating step through `slotInv`. That adds an invariant opening to two step
   proofs.
3. **The pending vote** must cover a candidate's own campaign. A candidate at `T₁` that crashes at
   `(tv, k < len)` restarts as a follower at `T₁` that voted for itself. `FollowerVotesOk` must allow
   that, which it appears to do (a restarted candidate already is one), but this needs checking.
   Also check `LeadAcksOk` for the minted-at-restart campaign.
4. **The trivial ack (F1)** adds a promise to rejections. Check `PromsFresh` (duplicate `(T, 0)` acks
   are idempotent map inserts) and `LeadAcksOk`.
5. **MsgSnap after a failed snapshot** (`raft.go:1657`: `PendingSnapshot = 0`, `Next = Match+1`).
   F2's disjunct must come from `Match ≥ 1`, or from `RecentActive`'s cause, a response at `L'`. If
   the proof's progress model does not track `RecentActive`, F2 needs it, or F3's `.snap` disjunct
   from the storage contract that a snapshot is at or above the compaction point
   (`StorageHolds`' `σ.b ≤ sv.Index`).
6. **A re-added peer** (`initProgress`, `RecentActive: true`, `Next = LastIndex`). This is covered,
   because its first MsgApp or MsgSnap is above `n0`. But the argument needs the leader's
   `LastIndex ≥ n0+1` at confchange time, which holds after `becomeLeader`'s append.



---

## A. What landing point A built (2026-11-29)

**The per-write law, as cut laws.** In place of the design's `SlotEnt.half` (a half-entered slot state), the
durable half (`raftState`, `ownDurGhost`) moves at each durable write that stops short of the batch to the
batch cut there, `RaftState.cutAt S0 snap es k` (`Protocol/RaftState.lean`), while the batch stays `queued` in the
slot, unchanged: nothing of it is minted until it is entered whole (`raft_enter`), at the write that completes it.
The slot is read, not written (`raft_cut_core`, `Protocol/EnterCutLaws.lean`). The node API (`InvNode.lean`) gives
the receive's batch as `readyEnterAt … WritePt.init` (a write point `(snap, k, tv)`, the tier-2 plan's shape) with
laws `readyEnterAt_cut` (live) and `readyEnterAt_crashCut` (at a crash) to a later point, and `readyEnterAt_live`,
`readyEnterAt_crash` (enter from any cut). At A the cut points are those with `tv = false` of a batch that keeps
the term **and the vote** (`NodeDriverState.CutOkAt`); tier 2 (and #67) add points with `tv = true` and the lag
disjunct, keeping the law. No pending vote, no lag disjunct.

**The cut's invariants** (`durPers_cut`, `Protocol/EnterCut.lean`), from `durPers` of the state before the batch
and of the batch's state, as the design's section 1 item 3 says, with one addition the design missed: a cut can
drop stored entries (the cut log is `F0[..firstNew) ++ es[..k]`), which is only sound when they conflict with the
batch. Raft hands a `Ready` whose entries start at the stored log's end or at a conflict, and a snapshot only
when the stored log does not hold it, but the proof does not carry that fact; so a cut point requires it
(`CutOk`): the first new entry not held by the stored log with its term (resp. the snapshot's id). The driver
checks it on its image before the `Ready` (`entsSplit`, `snapSplit`) and writes the entries whole when it fails.
(Without it, a `Ready` whose entries repeat stored ones, e.g. after a same-`Ready` truncation and re-append by a
later leader, would be cut to a log shorter than the stored one with no divergence below the cut, and an
acknowledgement above the cut would have no history there. etcd's WAL, which truncates at each record on replay,
produces exactly such prefixes: tier 2's WAL case must handle them, by a stronger divergence witness.)

**The driver** (`examples/raft/kvraft/split.go`): a `Ready` that keeps the term and the vote is written, in etcd's
order, as (1) the snapshot alone if `snapSplit`, (2) entry chunks at random cut points if `entsSplit` (and
`snapSplit` with a snapshot), (3) all the entries, (1)-(3) with the HardState before the `Ready`, then (4) the full
image; all in the one `dmu` hold that applies the `Ready` to the storage (so the snapshotter, which may write the
current image, never writes one of the `Ready` before its writes are done). A `Ready` that changes the term or the
vote is written atomically (tier 2 removes that). `openStorage` accepts a stored commit below the log's start.

**Not covered at A:** a term or vote change torn from its entries (tier 2); a cut whose `CutOk` fails (written
whole); a torn record within an entry (out of scope).
