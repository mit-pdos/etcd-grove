# #66 landing point A packet for Upamanyu: kvraft writes a `Ready` as several durable writes

Branch `kvraft-noatomic/2026-11-29` (mit-pdos/etcd-grove). Design and what was built:
`notes/kvraft-noatomic-design.md` (section A at its end). Ledger: `notes/specs-only/ledger.md`, the two
2026-11-29 #66 entries.

## 0. The raft fork

`RAFT_REV` = `f3888e784` (`raft37-goose-lean-a2-commitraise`), `RAFT_NOAX_REV` = `099a772b7`
(`raft37-goose-lean-noax-wire-core-commitraise`): on the previous pins, step 1 (`newRaft` raises the term to the
log's last entry's term, dropping the vote) and fix 2 (`newRaft` raises a loaded HardState's commit below the
storage's first index − 1 to it), each with its tests. Only `newRaft`'s translation changes.

## 1. `newRaft` (`Spec/go_etcd_io/raft/v3/newRaft.lean`)

**Today.** The loaded hard state is restored as is: `s.term = hs.Term`, `s.vote = hs.Vote`, the commit
`committedAfter prev hs` (`prev.index` for an empty hs, else `hs.Commit`), under the premise
`prev.index ≤ hs.Commit ≤ last`.

**With this change.**

    committedAfter prev hs := if HsEmpty hs then prev.index'
      else if uint.Z hs.Commit' < uint.Z prev.index' then prev.index' else hs.Commit'
    raisedTerm last hs := if uint.Z hs.Term' < uint.Z last.term' then last.term' else hs.Term'
    raisedVote last hs := if uint.Z hs.Term' < uint.Z last.term' then W64 0 else hs.Vote'
    -- premise: (HsEmpty hs ∨ uint.Z hs.Commit' ≤ prev.index + |ents|)   (the `prev ≤ hs.Commit` half dropped)
    -- post: s.term = raisedTerm (plogLast σ.prev σ.ents) hs ∧ s.vote = raisedVote (plogLast σ.prev σ.ents) hs

`NewRawNode.spec` (raft-internal: only raft's own proofs call it) gains the premise
`(plogLast σ.prev σ.ents).term ≤ hs.Term` (the term raise does not fire), proved by each caller: from the fresh
storage (`setupNode`), and at a restart from the restarted ghost's term bound (`ownRaftGhost_terms_le`) and
`σ.hs.Term = S.term`; `restartSpec`, `RestartNode.spec` and the `emptyStart*` specs take no new premise.

**Why.** The code does this (step 1, fix 2).

**Risk.** None for clients: the premise is weaker; the post states what the code does. Every caller that
starts from a fresh or bootstrap storage, or (RestartNode) from a storage that holds `S`, shows the term raise
does not fire.

## 2. raft's restart contract, `StorageHolds` (`Proof/go_etcd_io/raft/v3/NodeApiVocab.lean`)

**Today** (after #64):

    σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
    σ.b ≤ σ.commit ∧ σ.commit ≤ uint.nat S.commit ∧
    (∀ sv, σ.snap = some sv → σ.b ≤ sv.Index ∧ sv.Index ≤ σ.commit) ∧ …

**With this change.**

    σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote ∧
    σ.b ≤ uint.nat S.commit ∧ σ.commit ≤ uint.nat S.commit ∧
    (∀ sv, σ.snap = some sv → σ.b ≤ sv.Index ∧ sv.Index ≤ uint.nat S.commit) ∧ …

(the log conjuncts unchanged). `RestartNode.spec`: the premises on `Applied`, the configuration point `a` and the
bootstrap log read `σ.rcommit = max σ.b σ.commit` in place of `σ.commit`; the post's `nodeDriver` hard state is
`σ.rhs` (`σ.hs` with its commit raised to `σ.rcommit`), what raft restarts at.

**Why.** In etcd's order a `Ready`'s snapshot is durable before the HardState that covers it; a crash between them
leaves a stored commit below the log's start, which raft now raises (fix 2). The bound `σ.b ≤ S.commit` holds
because the base is a committed snapshot or a compaction at or below the applied index.

**Risk.** A premise of `RestartNode`'s update, so weaker is easier for clients (KvRaft, Antithesis, the server's
WAL proved the old conjuncts, from which the new ones follow). Some clients also *read* the dropped conjuncts out
of their own `StorageHolds` invariants (the server's WAL laws; kvraft's image lemmas): the server keeps the old
form as `StorageHoldsHF` (the hard-state-first form, implying `StorageHolds`) in its internal invariants (its
statements' text changes, not their meaning, e.g. `Spec/.../etcdserver/raftNode__stop.lean`); kvraft no longer
has it (its snapshot write leaves the commit below the base) and its invariants say what it keeps instead.
`restartStorage`'s freeze point is now at most `σ.rcommit`, and it gives `nodeCommitLb γ K σ.rcommit`. On raft's side the restart starts at commit
`σ.rcommit`, within `[base, S.commit]`, which `raft_restart` already handled for any commit in that range.

## 3. The node API's *enter* (`Proof/go_etcd_io/raft/v3/InvNode.lean`)

**Today.** The receive (`readyGot`) gives `readyEnter n γ N id st st' ms`: the durable state moves from
`st.durable` to `st'.durable` in one step (live, or at a crash).

**With this change.** The receive gives `readyEnterAt n γ N id st st' ms WritePt.init` (sealed), the batch at a
write point `wp = (snap, k, tv)`, with the client's durable state `st.cutState st' wp` (the batch cut there:
`RaftState.cutAt`, its snapshot if written and its first `k` entries, the term and vote not written). Laws:

- `readyEnterAt_init`: at `WritePt.init`, the old `readyEnter` (clients that write a `Ready` at once are unchanged
  but for this line);
- `readyEnterAt_cut` / `readyEnterAt_crashCut`: at a durable write that stops short of the batch, the durable state
  moves from the cut at `wp` to the cut at a later `wp'` (live; or at a crash, giving the id's vacancy back), if
  `CutOkAt wp'`: the `Ready` keeps the term and the vote, `wp'` writes neither, its snapshot is written iff the
  `Ready` has one, and `CutOk` (part way through the entries; the first new entry not held by the stored log with
  its term — raft appends at the log's end or at a conflict; a snapshot whose id the stored log does not hold);
- `readyEnterAt_live` / `readyEnterAt_crash`: the batch entered from any cut, at the write that completes it.

**Why.** A client writing a `Ready` as several durable writes (snapshot, entry chunks, entries, HardState) needs a
restart state at each. Nothing of the batch (acknowledgements, votes, campaigns) is minted until it is entered
whole, before any of its messages leaves.

**Risk.** The cut states' durable invariants are new reasoning (`durPers_cut`, `Protocol/EnterCut.lean`): below the
cut the stored log or the batch's; above it, the conflict at the first new entry (or the snapshot) gives a
divergence for every history, and no acknowledgement of the current term lies above it. `CutOk`'s conflict
condition is one raft meets but the proof does not carry: the client checks it (kvraft: on its image before the
`Ready`) and writes the entries whole otherwise; dropping it would need a stronger divergence witness in raft's
invariant (the WAL's replay produces such cuts: tier 2). The trust base is unchanged.

## 4. `kvraft_robust` / `kvraft_udp_robust`

Names and statement texts byte-identical. The program they verify changed (`Replica.run`, `split.go`): a `Ready`
that keeps the term and the vote is written in etcd's order as several durable writes of the replica's file, each a
whole image — the snapshot alone (if the stored log does not hold it), entry chunks at random cut points (whole
entries; if the entries start at a conflict or at the log's end), all the entries, each with the HardState before
the `Ready`, then the new HardState — all in the `dmu` hold that applies the `Ready`. A `Ready` that changes the term
or the vote is written atomically.

**New coverage:** a snapshot durable apart from its entries and HardState (fix 2's state); torn whole-entry
prefixes of a `Ready`'s entries; with #64's, the entries apart from the HardState.

**Not covered:** a term or vote change torn from its entries (tier 2: the lag disjunct, the message fact); a cut
whose `CutOk` fails (written whole); a torn record within an entry (out of scope, as decided).

## 5. kvraft's own invariants (internal; for review)

`KdFileOk`'s `prev ≤ commit` became `snap ≤ max prev commit` (a file left after write 1 has its commit below the log's
start); `dmu`'s hard-state ghost holds the driver's hard state with the image's below it (after a restart raft's is
`σ.rhs`, the image keeps the stored commit); the file record of a write's window holds `readyEnterAt … wp` and the
write's move (cut further or enter), which the boot after a crash applies (`readyEnterAt_crash`/`_crashCut`) or
discards (`nodeCrash`); the `dmu` phase is `idle` only. Proofs: `SplitDefs`/`SplitPlan` (each image's durable state),
`splitImages`, `Storage.saveReady`, `Replica.run`; `persistEntries`/`entriesHardState`/`ContractLemmas` deleted.
