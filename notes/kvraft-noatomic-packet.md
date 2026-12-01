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

## S0 (2026-11-30): write points that write the term and vote (#67's order), one API with A's

Branch `raft-staged-enter-s0/2026-11-29`. Ledger: the 2026-11-30 S0 entry. Design decision (lead, S0): the points
with `tv` are **crash-only**. A client writing a `Ready` term-first (hard state with the new term and vote and the
old commit, then the entries, then the commit) needs no live law: it enters the batch at the write that completes its
entries (`readyEnterAt_live`; the commit may lag, #64), and after a crash moves the durable state from its last
recorded point to the point the storage kept. So the pending vote never sits in a live `raftState`, and the RawNode
API's `raftState_open`/`rawNode_vote` stay as they are.

### `readyEnterAt_crashTV` (new law, `InvNode.lean`) and `CrashOkTV` (new, `NodeApiVocab.lean`)

**Today.** Only `readyEnterAt_crashCut` moves the durable state at a crash, to points with `tv = false`, and only for a
`Ready` that keeps the term and the vote (`CutOkAt`).

**With this change.**

    def NodeDriverState.CrashOkTV st st' wp := wp.tv = true ∧ ∃ es L, st'.handling = some (es, L) ∧
      (wp.snap = L.isSome ∨ (wp.snap = false ∧ wp.k = 0)) ∧
      CutOk st.durable (if wp.snap then L.map (·.snap) else none) es wp.k
    theorem readyEnterAt_crashTV : ↑N ⊆ E → st.CrashOkTV st' wp' → wp.le wp' →
      ⊢ crashed -∗ nodeCrashTok γ id x -∗ nodeArm n γ x -∗ nodeRunning n γ N q -∗
        readyEnterAt n γ N id st st' ms wp -∗ raftState γ id (st.cutState st' wp) ={E}=∗
        raftState γ id (st.cutState st' wp') ∗ nodeVacant γ id

`cutState` at a `tv` point is `RaftState.cutAtTV` (the cut, with the `Ready`'s term and vote); at `tv = false` it is
unchanged.

**Why.** #67's Split leaves, after its first write, the new term and vote with the old log (`/shared/tmp/i67-step0.md`);
any write in between (a prefix of the entries) is covered too.

**Risk.** New reasoning in raft only: `durPersR_cut` (`Protocol/EnterCut.lean`) gives the point's durable invariants,
the batch's vote **pending** (`durPersR`: the vote and the campaign records before it in the batch are entered by
`raft_vacant_mint` at the vacancy after the crash; the batch's acknowledgements, never sent, are lost). It needs the
`Ready`'s term and vote past the durable state's (`DurTVLe`), which raft now carries internally (`PhsOk`, the handout,
`readyCut`, `readyEnterAt`); no client premise. `promJust` now reads only the campaign records' fragments (all its
producers already did). For clients: additive, nothing changes for kvraft, the server or Antithesis.

### `StorageHolds`' lag disjunct, and the restart's hard state

**Today.** `StorageHolds S σ` pins `σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote`; `RestartNode`'s post gives the driver the
hard state `σ.rhs`; `NewRawNode.spec` (raft-internal) assumes the term raise does not fire.

**With this change.** `((σ.hs.Term' = S.term ∧ σ.hs.Vote' = S.vote) ∨ (uint.Z σ.hs.Term' < uint.Z (plogLast σ.base σ.ents).term'
∧ (plogLast σ.base σ.ents).term' = S.term ∧ S.vote = W64 0))`, the rest unchanged (the old form `StorageHoldsTV`); the
restart specs' post hard state `σ.rhsAt S` (= `σ.rhs` under the first disjunct); `NewRawNode.spec` without the premise, its
post at `raisedHs`.

**Why.** #66's order: entries durable before the hard state, raft's step 1 restarts at the log's last term with no vote.

**Risk.** The premise is weaker. The post names `σ.rhsAt S`: clients rewrite with `rhsAt_of_tv` (kvraft, Antithesis and the
server did; their invariants keep the old form as `StorageHoldsTV`). Nothing produces the lag disjunct yet: T1.

### Merged with lean 11e85fb3aa: the campaign link and closure

Lean's `durPers` now has the campaign link (`campLink`: the campaign record of the durable term is a prefix of the
durable log, unless another node leads that term) and the closure (the durable term has a campaign key). At a term
change torn from its entries they fail: a self-campaign whose campaign log has entries not yet durable, and a term the
node never closed (the restart's raise, T1). Raft is safe there (a restarted node can never lead its durable term again),
but the invariant rejects it. **So, until the link and closure are relaxed for such a node, `CrashOkTV` covers only a
`Ready` that keeps the durable term (non-zero): a new vote at the same term.** `newRaft.spec`/`NewRawNode.spec`'s
lifetime premise (lean's `sn.t0 ≤ hs.Term`) now reads `sn.t0 ≤ raisedTerm …`; `RestartNode` attaches at `t0 := S.term`.

### What S0 enables, and what it does not

- Enabled, at the node API: every `(snap, k, tv = true)` with `k = 0` or `k < len` (entries where `CutOk` allows), for any
  `Ready` (term/vote change or not), at a crash; with `(tv, len)` the full enter (live or at a crash, as at A).
- Unchanged from A: the live cuts and crash cuts with `tv = false` for a `Ready` that keeps the term and the vote.
- Not enabled: #66's order with a term change (entries durable, hard state not): `CutOkAt` still excludes it; it needs T1
  (torn-state lemma, F1–F4).
- The RawNode API: staged by the next subsection (branch `raft-rawnode-staged/2026-11-30`).

### RawNode staging (2026-11-30, branch `raft-rawnode-staged/2026-11-30`, for #67)

**Today.** `RawNode.Ready.form`'s post (and `RawNode.Ready.spec`'s, `tracedTriple`'s) has one live `"Henter"`:
`ownDurGhost γ id rs.dur` moves to the batch's `readyDurable rs.dur (phsNext rs.phs h) L es`, nothing at a crash.

**With this change.** `"Henter"` is a pair over the same queued batch, an Iris `∧` (the client fires one):

    (∀ E q', ⌜↑(raftN γ) ⊆ E⌝ -∗ notCrashed -∗ ownDurGhost γ id rs.dur ∗ genView γ id x q' g ={E}=∗ …)   -- unchanged
    ∧ (∀ E q' D, ⌜↑(raftN γ) ⊆ E⌝ -∗ ⌜ReadyCrashPt rs.dur (phsNext rs.phs h) L es D⌝ -∗ crashed -∗
         raftCrashTok γ id x -∗ ownDurGhost γ id rs.dur ∗ genView γ id x q' g ={E}=∗
         ownDurGhost γ id D ∗ raftIdSlot γ id)

    def ReadyCrashPt S h' L es D :=                                  -- ApiVocab.lean
      D = readyDurable S h' L es ∨                                     -- the whole batch
      (h'.Term' = S.term ∧ h'.Vote' = S.vote ∧ ∃ k, CutOk S (L.map (·.snap)) es k ∧
        D = S.cutAt (L.map (·.snap)) es k) ∨                           -- A's cuts
      (h'.Term' = S.term ∧ S.term ≠ W64 0 ∧                            -- the term/vote points,
       ∃ snap k, (snap = L.map (·.snap) ∨ (snap = none ∧ k = 0)) ∧     -- for now of a term-keeping
         CutOk S snap es k ∧ D = S.cutAtTV h'.Term' h'.Vote' snap es k)  -- `Ready` (as `CrashOkTV`)

the node API's `CutOkAt`/`CrashOkTV` restated over the `RawNode`'s data (`rs.dur`, `phsNext rs.phs h`, `L`, `es`), from
the state before the batch (the RawNode API has no live cut). Proof: `rawReady_crash` (`InvRawnodeReady.lean`):
`raft_crash_enter`; A's cut by `raft_crash_cutQ`, `raft_crash`; `raft_crash_cutQTV`, `raft_crash`, `raft_vacant_mint`
(`rawReady_crashTV`). `DurTVLe` is the handout's last conjunct. The term/vote points are, for now, only those of a
`Ready` that keeps the durable term, a non-zero one (S0's restriction of `CrashOkTV` and `raft_crash_cutQTV`: a term
change torn from its entries breaks `durPers`' campaign link and closure, and waits on a design decision).

**Why.** #67: Antithesis' driver writes a `Ready` term-first (hard state, entries, commit) as several durable writes;
after a crash it needs to move raft's durable ghost to the point its storage kept, and to get the slot back for the
restart, as a node-API client does with `readyEnterAt_crashTV`.

**Risk.** Additive for clients: they project the live law (Antithesis' `node.drain`: `⟨Henter, -⟩`, the one change);
the server and kvraft use the node API, untouched. No new raft reasoning (the S0 lemmas, applied to the batch the
`Ready` cuts). The trust base and the top-level statements are unchanged. Antithesis' use of the crash law (its
crash/restart path over the split write) is its own next step.

### T1 (2026-11-30, #66 tier 2): the term/vote points of every `Ready`

Branch `raft-tier2-t1/2026-11-30`. Ledger: the 2026-11-30 T1 entry.

**`CrashOkTV` (`NodeApiVocab.lean`).** *Today:* `wp.tv = true ∧ st'.hardState.Term' = st.durable.term ∧
st.durable.term ≠ W64 0 ∧ ∃ es L, …`. *With this change:* `wp.tv = true ∧ ∃ es L, …` (the rest unchanged).
*Why:* #67's term-first order writes every `Ready`'s hard state first, a term change included. *Risk:* none for clients:
the premise of `readyEnterAt_crashTV` is weaker. Raft's side: `durPersR_cut` for a term past the durable one.

**`ReadyCrashPt`'s third case (`ApiVocab.lean`, `RaftNoAx`'s own copy).** *Today:* `h'.Term' = S.term ∧ S.term ≠ W64 0 ∧
∃ snap k, …`. *With this change:* `∃ snap k, …`. *Why, Risk:* as `CrashOkTV` (the RawNode API's crash law takes any point
`ReadyCrashPt` allows: more points for the client).

**`RaftNames` (`Protocol/Ghost.lean`).** *Today:* no constraint on `reVotes`' domain. *With this change:* a field
`reVotes_zero : reVotes !! W64 0 = none`. *Why:* the win mark (`winMark`, a node's term at the quorum `{0}`, which no win
can have) that the next boot mints for a campaign of the durable term that was never sent: `durPers`' campaign link holds
through it (`noLead`). *Risk:* none for clients: the allocation laws' statements are unchanged (`ownRaftGhost_alloc`
already takes `W64 0 ∉ ids`; the names are built inside it).

**Internal (for review).** `durPers`' link and closure: `noLead γ id T := (∃ L, isLeader γ L T ∗ ⌜L ≠ id⌝) ∨
⌜γ.reBoot ≠ [] ∧ T = W64 1⌝ ∨ winMark γ id T`; `campSet` (the key set, term `0`, or `noLead`). `durPersR`: a second
disjunct, a pending real campaign of `S.term` with no key entered, its invariants `□ (winMark γ id S.term ={raftLogN}=∗
durPers …)`; `raft_vacant_mint` mints the mark (the wins map's key is free: its keys are entered campaigns' terms). The
torn restart of #66 (entries durable, hard state not, term raised to the log's last) is `durPers_cutLag`
(`Protocol/EnterCutLag.lean`), against the divergence witness `cutWit`, not yet wired into the node API (T2 gives the
witness).


### T2 (2026-11-30, #66 tier 2): stage 1a, the lag cut laws over the receive's witness

Branch `raft-tier2-t2/2026-11-30`. Ledger: the 2026-11-30 T2 entry.

**No spec changed.** Clients see nothing new yet. Internal (`Protocol/EnterCutLag.lean`):

- `ackFrag γ v t i`: the fragment of an entered acknowledgement, at `i = 0` too (`isAcked` is trivial there).
- `cutWitM γ id S0 snap es`: T1's `cutWit` as the receive can give it, with F3's disjunct an entered acknowledgement of
  `L'` (`∃ i, ackFrag γ id L' i`); `cutWitM_cutWit` turns it into `cutWit` at the cut (F1: the entered maps' authority puts the
  acknowledgement in `E0`, `durPers` puts it at most `S0`'s term).
- `raft_cut_coreLag`, `raft_cutQLag`, `raft_crash_cutQLag`: the durable half to `S0.cutLag snap es k`, live (the batch stays
  queued) or at a crash, for any batch `S0.next T1 V1 c snap es` cut where `CutOk` allows, given `cutWitM`.

**Planned laws (not added; they need F4).** `CutOkLag st st' wp := wp.tv = false ∧ ¬ (st'.hardState.Term' =
st.durable.term ∧ st'.hardState.Vote' = st.durable.vote) ∧ ∃ es L, st'.handling = some (es, L) ∧ wp.snap = L.isSome ∧
(L.isSome ∨ 0 < wp.k) ∧ CutOk st.durable (L.map (·.snap)) es wp.k`; `cutState` at such a point `st.durable.cutLag …`
(unchanged at every point `CutOkAt` allows); `readyEnterAt_cutLag`/`readyEnterAt_crashCutLag` as `readyEnterAt_cut`/
`readyEnterAt_crashCut` with `CutOkLag` for `CutOkAt`. *Today:* a `Ready` that changes the term or the vote is entered whole.
*With:* it may be cut at entry chunks and its snapshot, live and at a crash. *Why:* #66's order (entries before the hard
state) for every `Ready`. *Risk:* additive (new laws, a new vocabulary case); no client premise (the witness is
`readyEnterAt`'s internal fact).

**What blocks them (two defects of the plan, ledger).** F4: the volatile half does not know the batch's base state `S0`
(`ownRaftGhost` holds the virtual maps only; the slot forgets an entered batch's state, so the plan's fallback fails when the
queue is empty). Proposed: a per-generation ghost variable `CrashNames.d` (the last cut's state), half in `ownRaftGhost` with
the volatile clause, half in `ownRawNode`/`ownRawNodeAt` at `rs.dur`, agreed at the cut by `nodeCrashInv_agree`. Its cost:
every `ownRaftGhost` construction (about 40 `ownRaftGhost_intro` calls and 95 unfoldings) and every `ownRawNode(At)`
construction (about 80) carries the new conjunct; the log-changing steps (`app_accept`, `propose`, `win`, `snap_restore`,
compaction, the cut, the boot) re-establish the clause. F1: `isAcked` at index `0` is trivial and `durFrags` gives
acknowledgements as `isAcked`, so the rejection's `isMessage` must carry `ackFrag` itself. F2/F3 as planned (the leader's
per-peer `Next` companion of `PrvalsOk`; `msgF3` a conjunct `True` but for `.app`/`.snap`).

**Stage 1b design, refined (2026-11-30, approved by the lead; started: see "Stage 1b, built" below).** The volatile clause is per entry, with no
quantification over full prefixes or batch decompositions. Let `new D0 f := uint.Z D0.base.index' < uint.Z f.index' ∧
plogTermAt D0.base D0.ents f.index' ≠ some f.term'`. `cutWitV γ id D0 b l` is persistent and says two things:
- (A) `new D0 b → witE γ id D0 b true`;
- (B) `∀ e ∈ l, new D0 (entId e) → witE γ id D0 (entId e) false`.

`witE` is `cutWitM`'s body for one entry: a leader's full log `X` of a term `L'` with `D0.term ≤ L'` holding the entry,
F3's disjunct, and `commitIn γ X f.index' L'` when the entry is the base. It is maintained as follows:
- a step that keeps `s.base`/`s.log`: by congruence (the clause reads only them and `D0`);
- a leader's append (`propose`, `win`): self-witness of term `s.term`;
- `app_accept`: the message's leader log (its entries are in `l'` of `leadPrefix`; `L' = m.term = s.term ≥ D0.term`);
- `snap_restore`: (A) from `.snap`'s `commitIn`; the log becomes empty;
- the cut: reset to `D0 := S'` (both (A) and (B) are vacuous for the batch's own state).

The cut-side lemma gives `cutWitM γ id D0 snap es` from `cutWitV`, `DurFull (D0.next T V c snap es) (fp ++ l)`, `CutOk`
and `snap.isSome ∨ 0 < k`, under two facts the `RawNode` discharges at its `Ready` (stage 3):
- (H1) a pending snapshot is the volatile base;
- (H2) without one, the batch's first entry is above the volatile base (the unstable entries are above `prev`).

**F3 entanglement.** `app_accept`/`snap_restore` need F3's disjunct, which needs F2 at the sender. To keep stage 1b green
without F2, `witE`'s disjunct gets a fourth case, the received message itself (`∃ m, isMessage γ m ∗ ⌜m.term = L' ∧
m.dst = id ∧ …⌝`), removed in stage 2 by `isMessage_msgF3`. `app_accept` may then need a hypothesis `m.dst = id` from its Go
callers (to check).

**Stage 1b, built (2026-11-30, second session; commits `a0fd9fecda`, `c4cd6ac379`).** No spec, top-level text,
axiom, `sorry` or trusted code changed; wired into `ownRaftGhost` by step 2a (third session, below; the laws have
since moved, item 1 of the remaining work says where).

- `GhostState.lean` (before `ownLogGhost`): `ackFrag` (moved from `EnterCutLag`), `DNew D0 f`, `MsgCarries id L' f m`
  (the interim fourth case: `m.term = L'`, `m.dst = id`, `f` an entry of an `.app` or the id of a `.snap`), `msgF3 γ m`
  (F3's planned shape, with `ackFrag`; `True` but for `.app`/`.snap`), `witE γ id D0 f b` (the last conjunct
  `⌜b = false⌝ ∨ commitIn γ X f.index' L'`), `cutWitV γ id D0 b l` (`□ ((⌜DNew D0 b⌝ -∗ witE … b true) ∗ ∀ e, ⌜e ∈ l ∧
  DNew D0 (entId e)⌝ -∗ witE … (entId e) false)`), and `durWit γ id s := ∃ D0, cutWitV γ id D0 s.base s.log ∗
  ⌜D0.term ≤ s.term⌝` (persistent; the ghost variable binds `D0` in 1b's second half).
- `Protocol/CutWitV.lean` (new): `cutWitV_reset` (against the cut state `S`, given `DurFull S (fp ++ l)`, `FullOk b fp`,
  `PlogWf b l`), `cutWitV_ext`, `witE_self`/`cutWitV_append_self` (a leader's append, from `leadFull γ T X`),
  `witE_app`/`cutWitV_accept` (from the message; `plogMaybeAppend_mem` gives the membership premise),
  `cutWitV_restore`, `witDis_elim` (F3 removes the interim case), and **the cut-side lemma `cutWitV_cut`**: `CutOk D0
  snap es k → (snap.isSome ∨ 0 < k) → (H1: ∀ sn, snap = some sn → snapId = b) → (H2: snap = none → ∀ e0, es.head? =
  some e0 → e0 ∈ l) → □ (∀ m, isMessage γ m -∗ msgF3 γ m) -∗ cutWitV γ id D0 b l -∗ cutWitM γ id D0 snap es`. H2 is
  stated as membership (the unstable entries are a suffix of the log, `log = sents ++ uents`), not through `DurFull`.
  At the state level: `durWit_congr`, `durWit_reset`, `durWit_append_self`, `durWit_accept` (premises `m.ty = .app`,
  `m.dst = id`, `m.term = s.term`, base and term kept, membership), `durWit_restore`.
- `app_accept`'s `m.dst = id`: available. `StepC.appAccept`/`StepR.appAccept` (and `snapRestore`) carry it; the
  dispatchers (`Refinement.lean:5776`, `RefinementDyn.lean:856`) drop it today (`_`, `h2`): add it to
  `ownRaftGhost_step_app_accept`'s and `_snap_restore`'s hypotheses and pass it.

**Remaining work of stage 1b (exact).**

1. *The conjunct, without the ghost variable (step 2a): **done** (2026-11-30, third session, commit `3457bc791f`).*
   `ownRaftGhost`'s last conjunct is `"#Hdw" ∷ durWit γ id s`, `ownRaftGhost_intro`'s last premise `durWit γ id s`.
   The laws moved down (CutWitV imports `EnterCutLag`, above every step): the pure lemmas, `cutWitV_reset`/`_ext`/
   `_append_self`, `witE_self`, `durWit_congr`/`_reset`/`_append_self` and the new `durWit_boot` and
   `plogTermAt_full_mem` into `GhostState.lean` (end of `crash3`); `isMessage_snap_lead`, `witE_app`,
   `cutWitV_accept`/`_restore`, `durWit_accept`/`_restore` into `Refinement.lean` (after `isMessage_app_inv`);
   `CutWitV.lean` keeps `msgF3_app`/`_snap`, `witDis_elim`, `cutWitV_cut`. `durWit_append_self` takes the term `T`
   (`s'.term = T`) so that `leadFull γ T X` matches the leader's fact. Per step: `durWit_congr` at every step keeping
   the log and base (higherTerm: `Int.le_of_lt Hlt`; campaign: `word`); win (`ownRaftGhost_step_win_reg`'s last
   phase) and propose: `durWit_append_self` with `Hfull2`/`HLf` (the new state's `leadFull`); `app_accept`:
   `durWit_accept` (`plogMaybeAppend_mem … Happ`); `snap_restore`: `durWit_restore`; both now take `m.dst = id`
   (second premise), which the dispatchers (`Refinement.lean`'s `StepC` one, `RefinementDyn.lean`'s `StepR` one) pass;
   the cut (`ownRaftGhost_cutQ`): `durWit_reset S'` with the node's `fp` (`ownLogGhost_cmt`/`_wf` through
   `persistent_entails_right`) and the cut's `DurFull`; `raft_restart`: `durWit_reset S` (its `HI1r`); `raft_start_boot`:
   `durWit_boot` (against `{RaftState.init with ents := γ.reBoot}`). The same-state rebuilds (`Traced*`, `iframe …
   Hrd Hdw`) and readers needed nothing else; no `Facts.lean` alloc site builds `ownRaftGhost`. **Tactic facts**
   (corrects the earlier note): `durWit_congr γ id s _ (by rfl) …` does **not** work: the `by rfl` premise is elaborated
   before `iapply` unifies the conclusion with the goal and assigns `?s' := s`; write the premises as `?_` and close them
   after: `iapply durWit_congr γ id s _ ?_ ?_ ?_ $$ Hdw` then `all_goals first | rfl | exact Int.le_refl _`. A
   `ihave … := lemma $$ Hlg` consumes the spatial `Hlg` even for a pure conclusion; use
   `icases persistent_entails_right (wand_entails (lemma …)) $$ Hlg with ⟨…, Hlg⟩`.
   *Not done, for 2b/stage 3:* the cut does not yet output the old `durWit γ id s` (with `D0` free it carries
   nothing; with the binding, `ownRaftGhost_cutQ` gives the old `cutWitV` against `rs.dur` for `cutWitV_cut`).
   **The boot, a gap for 2b:** a booted node's `rs.dur` is `RaftState.init` (`raft_start_boot`'s `ownDurGhost γ id
   RaftState.init`), but its log is the bootstrap log, whose entries are new to `init` and have no leader of term `1`
   to witness them; 2a resets against the state holding them, which 2b's binding (`D0 = rs.dur`) does not allow. 2b
   needs a boot case in `witE` (an entry of `γ.reBoot`: `isCommitted γ γ.reBoot`, `boot_facts`) or the cut-side lemma
   to treat a bootstrap position as not new (the lag cut of the boot `Ready` restarts on a prefix of `γ.reBoot`).
2. *The binding (step 2b).* `CrashNames.d : GName` (toList/toList_inj to eight names), allocated in `raft_arm`;
   `durWit` becomes `∃ D0, cview γ id CrashNames.d (1 : Qp).half D0 ∗ cutWitV … ∗ ⌜…⌝` (spatial); `ownRawNode`/
   `ownRawNodeAt` gain `cview γ id CrashNames.d (1 : Qp).half rs.dur` (a new last conjunct and `ownRawNode_intro_tr`
   premise: ~50 constructions, most passing it through). `raftArmed` holds `∃ D, ghostVar x.d 1 D`; `raft_stop` takes
   the RawNode's half too: `ownRawNode_ghost` (`InvNodeRun.lean:1925`) returns it with `ownRaftGhost`, so `run`'s
   `stopAns` and `node__Stop` carry it, and `rawNode_vacate_holds` takes it from the unfolded node. `raft_restart`/
   `raft_start_boot`/alloc set it to the started state and return the RawNode's half (its builders,
   `RestartNode`/`RawNodeStart`/`TracedStartNode`/`NewRawNode`, put `rs.dur` at that state). The cut
   (`ownRaftGhost_cutQ`) takes the RawNode's half, agrees `D0 = rs.dur` (`nodeCrashInv_agree` on the two `cview`s and
   `genView`'s arm), and sets both to `S'`; its caller (`InvRawnodeReady`'s handout) passes the half and gets it back
   at `S'` = the new `rs.dur`.
   **Step 2b: done (2026-11-30, fourth session, commit `7516a0571b`; full build 32,303 jobs).** First stopped
   for a decision (the blocker below); the lead approved (a), so it is built as described here. Precondition
   strengthened in meaning, text unchanged: `RawNode.Bootstrap.spec` and `setupNode.spec`, through
   `bootInit` (`ApiVocab.lean`, and RaftNoAx's own copy), which now also holds `cview γ id CrashNames.d ½
   RaftState.init`; only raft's `TracedStartNode` builds it (from `raft_start_boot`), no client outside raft
   (RaftWitness has separate copies). Also internal: `stopAns` and `ownRawNode_ghost` carry the half; the
   `wp_applyConf_dyn{,_g}` lemmas and `rawNode_applyCC_reseal` take it; `ownRawNodeReadyS`'s view is at
   `rs.dur` before the hand-out (`h = false`) and at the batch's state after it (`ownRawNodeReady_abandon`
   keeps `rs.dur`). The handout drops the old clause `ownRaftGhost_cut` hands out (stage 3 uses it).
   The protocol half holds:
   - `CrashNames.d` (eight names, so `toList_inj` changed). `raftArmed` holds `∃ D, ghostVar x.d 1 D`
     (whole, outside the crash invariant), and `raft_arm` allocates it. `dview_start`/`dview_update`/
     `dview_join` (in `GhostState`, after `raftCrashTok`) set the two views, agree and set them, and join
     them through `nodeCrashInv_agree`.
   - `durWit` is spatial: `∃ D0, cview γ id CrashNames.d ½ D0 ∗ cutWitV … ∗ ⌜D0.term ≤ s.term⌝`, as
     `ownRaftGhost`'s `"Hdw"`. Every step site from 2a works unchanged (the last `iapply` goal gets `Hdw`).
     `durWit_reset` and `durWit_boot` take the view.
   - `raft_stop` takes the `RawNode`'s half (`∃ D, cview … D`). `raft_restart` and `raft_start_boot`
     return it, at `S` and at `RaftState.init`. `ownRaftGhost_cutQ`/`_cut` take it at `D`, agree
     `D0 = D`, set both to `S'`, and hand out `cutWitV γ id D s.base s.log ∗ ⌜D.term ≤ s.term⌝` for
     stage 3.
   - **The boot gap: a boot case in `witE`** (`∨ ⌜b = false ∧ plogTermAt base0 γ.reBoot f.index' =
     some f.term'⌝`), and `durWit_boot` against `RaftState.init`. `cutWitV_cut` gains (H0): without a
     snapshot, the batch's first entry is not a bootstrap position. *Why this choice, not a cut-side
     "not new":* `DNew` keeps its plain meaning, so reset, congruence and accept are unchanged. The boot
     witness is `okL`'s existing third case (`X = γ.reBoot`), so the boot `Ready`'s lag cut (stage 3)
     only needs `cutWit`/`cutWitM` to gain the same case, which `hist_wit` accepts at `j ≤ x ≤
     |reBoot|`. Treating boot positions as not new would still leave the boot `Ready` with no witness.

   The `RawNode` half is drafted and not checked:
   - `"Hdd" ∷ cview γ id CrashNames.d ½ rs.dur` in `ownRawNode`, `ownRawNodeAt` and `ownRawNodeIdle`.
     `ownRawNodeReadyS` holds it at the batch's state, `readyDurable rs.dur (mk s.term s.vote committed)
     L es`: the handout's cut sets it, and `acceptReady` records it as `rs.dur`.
   - It is the last premise of `ownRawNode_intro{,_tr,_static}` and `ownRawNodeAt_intro`, with about
     60 pass-through sites.
   - `RestartNode` and `RawNodeStart` take it from `raft_restart`.

   **The blocker.** `RawNode.Bootstrap` (inside `setupNode`) builds `ownRawNode` from `bootInit`
   (`ApiVocab.lean`: `ownRaftGhost γ id (bootPState bootLog)`, or the dynamic `ownRaftGhostR`). That is
   the precondition vocabulary of the exported `RawNode.Bootstrap.spec` and `setupNode.spec`, and it has
   no `RawNode` half. `D0` is existential in `ownRaftGhost`, so nothing in `bootInit` pins it to
   `RaftState.init`. Putting the whole variable in `durWit` with a full-or-half disjunction does not help:
   the cut cannot rule out a stray half when the `RawNode` holds none. Two ways on:
   - (a) `bootInit` gains `∗ cview γ id CrashNames.d ½ RaftState.init` in both arms. Only raft's
     `TracedStartNode` builds `bootInit` (from `raft_start_boot`'s new output), and no client outside
     raft constructs it. But it strengthens two exported specs' preconditions in meaning, with their text
     unchanged, so it needs the lead's approval.
   - (b) Another binding that does not go through `ownRawNode` (none found).

   *Left after (a)* (all done in `7516a0571b`):
   - apply the patch;
   - `bootInit` and its two `RawNode__Bootstrap` sites;
   - `TracedStartNode` (`raft_start_boot`'s new output into `bootInit`);
   - `stopAns` (`InvNodeChan`; named in `node.run`'s spec docstring only; its definition gains the half),
     `ownRawNode_ghost`, `node__Stop`, `node__run_gated`;
   - `rawNode_vacate_holds` (`raft_stop`'s new argument, from the unfolded node; the law's statement is
     kept);
   - the `TracedRawNodeAdvance:2170` site;
   - RaftTla's and RaftNoAx's own files;
   - regenerate the copies (`etc/gen-raft-tla.py`, `etc/copy-part.py`), then build.
3. Stage 3 (as planned): at the `Ready`, discharge H1/H2 and apply `cutWitV_cut` to the handed-out old clause; stage 2
   proves `isMessage_msgF3`.


**Stage 2 (2026-11-30, fifth session): F1 built; F2/F3 designed, not built.**

*F1, built.* No spec, top-level text, axiom, `sorry` or trusted code changed.
- `isMessage .appResp`'s reject branch is `⌜…⌝ ∗ ackFrag γ m.src m.term (W64 0)`. `ackFrag` (and its `Timeless`
  instance) moved before `isMessage`. Readers: `isMessage_appResp_rej_inv` (pure part, unchanged statement) and the new
  `isMessage_appResp_rej_ack`.
- `durFrags`' acknowledgement map is `isAcked γ id k.1 k.2 ∗ ackFrag γ id k.1 k.2` (an entered `(t, 0)` has a fragment
  too; `mint_one` builds both). New `durFrags_ackFrag : W.acks !! (t, i) = some () → durFrags γ id W ⊢ ackFrag γ id t i`.
- `ownRaftGhost_step_app_reject` mints the promise `.ack s.term 0` (as `_step_stale`: `ownLogGhost_ack_at` on
  `padoptLeader s m.src`; `ackInF`, `ackOk` and `hist` are vacuous at `0`; `PromsFresh_snoc` is trivial), and the
  rejection's `outMsgOk` is pending behind it (`outMsgOk_pend`, `durFrags_ackFrag`). Risk 4: `EvSorted` is
  `ownLogGhost_ack`'s, unchanged (an `.ack` at the node's term); `LeadAcksOk` holds (the state is a follower).

*F2/F3: why the planned shape does not fit, and the design that does.* The code-level proofs (`stepLeader`,
`maybeSendAppend`, `reset`, ...) are γ-free: `ownRaftPhys` and its accessors are pure in the `NState`, and a message's
`isMessage` is built by the protocol step (`StepC.sendApps`/`.win`, `ReplOk` = `AppOk ∨ SnapOk`, pure over `PState`),
which knows `matched` but not `Next`. So F2 cannot hold `ackFrag` itself, and F3 cannot be proved by the step from F2
unless the protocol state names the acknowledged peers. The analysis also showed which acknowledgements are needed:
- `Match ≥ 1` is already witnessed (`matchedOk`: `isAcked` at a non-zero index contains the fragment);
- an accept at index `0` is not, but `MaybeUpdate` then fails, and the probe shortcut (fork fix: only at
  `Next = Match + 1`) keeps `Next`, so no record is needed;
- **only a rejection** (`MaybeDecrTo`) lowers `Next` below the leader's own entries without a `Match` witness. It must be
  recorded at the leader.

Design (to build, in this order):
1. **The record.** `NGhost.ak : GMap (w64 × w64) Unit := ∅` (pairs `(peer, term)`, only grows) and `PState.ak` (the same
   field, default `∅`; `toPState`'s `ak := s.gh.ak`). Every `{ s with … }` keeps it; check `PState` literal builders.
   Its witness, `akW γ X := [∗map] p ↦ _ ∈ X, ∃ i, ackFrag γ p.1 p.2 i`, is persistent, a third part of `ghostRest`'s
   `xfW` (as `xtW`).
   `raft.Step` records `(m.From', s.term)` at a leader receiving an `MsgAppResp` of its term that is a rejection (F1) or
   an accept at a non-zero index (`isAcked`'s fragment), before the step, as `dispatch_AppRespX` records `xt := Y`.
   This needs `ownRaftPhysC_ak_record`, `stepGates_ak`, `ownStepGhost_ak_record`, and `ownRaftGhost` moved from
   `toPState s` to the recorded state (it reads no `ak`: a defeq lemma). Unlike `xt`, it must come before the ghost
   steps, because the arm's own `sendAppend` needs it. The traced receive paths (`TracedRaftStepRecvLead*`) take the
   same record.
2. **F2, pure.** `PrvalsOk` (or a sibling conjunct `"%Hprak"` of `ownRaftPhys`; its builders are only in
   `InvRaftPhys.lean`, 28 sites, and `ownRaftPhysC_pr_upd` has 5 callers). Let `TermFrom s x := ∀ j t, x ≤ uint.Z j →
   plogTermAt s.logst.prev (sents ++ uents) j = some t → t = s.term` (the base included). Per tracked peer `v` of a
   leader:
   `(s.gh.ak !! (v, s.term)).isSome ∨ (uint.Z p.matched ≠ 0 …witnessed…) ∨ (TermFrom s (uint.Z p.next) ∧
   (p.state = .snapshot → TermFrom s 0) ∧ (p.state = .replicate → TermFrom s (uint.Z p.matched + 1)))`.
   The `Match ≠ 0` disjunct is needed only if the record of non-zero accepts is dropped.
   It is kept:
   - by `reset` (`Next = lastIndex + 1`: vacuous) and `becomeLeader` (self `BecomeReplicate`: vacuous; the appended
     entry has the term);
   - by the log's leader changes (`ownRaftPhysC_log_at`: an append of the term's entries; compaction keeps `TermFrom`);
   - by `SentEntries` (`Next` grows), `MaybeUpdate` (an accept at a non-zero index is recorded), the probe shortcut
     (`Next = Match + 1`), `MaybeDecrTo` (recorded), and `BecomeProbe` from Replicate (`Next = Match + 1`) and from
     Snapshot (`TermFrom s 0`; this covers risk 5, the failed snapshot's `Next = Match + 1`);
   - by `BecomeSnapshot` (sent only when `Next ≤ base`, so `TermFrom s 0` follows from `TermFrom s Next`; needs the
     storage snapshot at or above the base);
   - by confchange's `initProgress` (`Next = max(LastIndex, 1)`; risk 6). This needs the leader's last entry to be of
     its term, from the ghost (`campOwn`: `(plogLast …).term' = s.term`) at `applyConfChange`, since inside
     `becomeLeader` the code-level invariant cannot state it before the append.
3. **F3.** `AppOk`/`SnapOk` gain `(∀ e ∈ m.entries, e.Term' = m.term) ∨ (s.ak !! (m.dst, m.term)).isSome` (resp.
   `m.logterm = m.term ∨ …`). `maybeSendAppend` proves it from F2 (entries from `Next`). `maybeSendSnapshot` proves it
   from F2 and `sindex ≥ base ≥ Next`. `isMessage .app`/`.snap` gain `msgF3 γ m` as a last conjunct (fix the readers'
   patterns). The `sendApps`/`win` ghost steps build it from the premise and `akW γ s.ak`.
   `ownRaftGhost_stepC` (and the dynamic dispatcher) take `akW γ s.ak` as a persistent premise. Every `StepC`
   constructor keeps `ak` (lemma by cases), so it holds along `trans`. Then `isMessage_msgF3` is an unfold.
4. **Elimination.** With `isMessage_msgF3`, `witE_app`/`durWit_accept`/`durWit_restore` produce `cutWitM`'s disjunct
   directly; drop `MsgCarries` and `witE`'s fourth case, and drop `cutWitV_cut`'s `□ ∀ m, …` hypothesis.

Cost estimate: (1) and (2) touch `raft__Step.lean`, the traced receive files, `InvRaftPhys.lean`, `StepGhostMode.lean`,
`Defs.lean`, `stepLeader/Rest.lean`, `raft__maybeSendAppend`/`maybeSendSnapshot`/`sendHeartbeat`/`reset`/`becomeLeader`/
`switchToConfig`, and the `PrvalsOk` readers (about 25 files). (3) rebuilds from `Protocol/Model.lean`. At least three
full builds.

**Stage 2, step 1: stopped before any code (2026-11-30, sixth session).** The record `ak` cannot be added without changing
`Spec/` text, which this stage may not do. Nothing was built. The head is still F1 (`dbd17f433f`).

- *In `NGhost` (the design's place):* `raft.Step.spec`'s `"%Hframe"` gives `NetFrame s s'`, so `s'.gh = s.gh`, for every
  `MsgAppResp` from another node while `s.lt = 0`. That is exactly the leader's reject or accept the record must happen at.
  `"%Hxwframe"` (`s.lt ≠ 0`) lists the `gh` fields a step may change (`xw`, `xt`, `xs`, `xsrc`), and `ak` is not one of them.
  Both are text of `Spec/go_etcd_io/raft/v3/raft__Step.lean`.
- *In a new `NState` field outside `gh`:* `raft.Step`'s frames leave it free. But F2 must be kept by `stepLeader`'s
  code-level proof at `MaybeDecrTo`, which needs `(m.From', s.term)` recorded. `stepLeader.spec` has no such premise. The
  `xt` precedent (`140481caa2`) added one as a Spec text change: `(s.gh.xt !! (m.From', s.term)).isSome`. Its post
  (`LeaderStepResultC`, Spec text) also fixes the reject arm's `s' = { sendMsgs s ms with prvals := pvs }`, so `stepLeader`
  cannot insert the record itself.
- *F2 on the ghost side instead (out of `ownRaftPhys`):* `raft.Step` cannot re-prove it after the step. `LeaderNonpropResultC`
  exposes the new `Progress` values only through `prvalsMatch` (`Next` is unconstrained), so F2 cannot be derived for the
  peers other than `From`.
- *`PState.ak`:* `StepOut` would see `ak` move at a `MsgAppResp`, so `StepC`'s receive constructors would have to allow it.
  `StepC` is the model the Antithesis `Sim/` proofs case on.

*Client grep (outside raft and its generated copies; `KvRaft/` is `copy-part.py`'s copy of RaftNoAx):*
- No `PState.mk`/`NGhost.mk` and no anonymous constructor.
- Antithesis `RunClusterBase.lean:35` (`rInit`) builds a `PState` literal. A defaulted field is fine there.
- Antithesis `HarnessCountable.lean:77` (`hc_pstate_countable`) encodes every `PState` field in a tuple, a left inverse.
  `ak` would have to be added to it (mechanical).
- `Dsverify/`'s `PState`s are other types.

*Ways on (the lead's decision):*
- (a) Accept the Spec text changes, as for `xt`:
  - `raft.Step.spec`: `"%Hframe"`/`"%Hxwframe"` allow `ak` to grow, by at most `(m.From', s.term)` at a leader's `MsgAppResp`.
  - `stepLeader.spec`: a premise `m.Type' = MsgAppResp → (m.Reject' = true ∨ m.Index' ≠ 0) → (s.gh.ak !! (m.From', s.term)).isSome`.
  - The traced `RaftTla` copies follow, and RaftNoAx's own `stepLeader` mirror.
  - Clients of `raft.Step.spec` (the `RawNode`'s `Step`, `TracedUntracedRaftStep`, `TracedRawNode`) read the frames; `Api`/`Linked` laws are unaffected if `ak` is internal to `ownStepGhost`.
- (b) Keep `PState` free of `ak`. F3 then reaches the ghost `sendApps`/`win` steps through the NState-level `ReplSends` (a
  conjunct over `s.ak`, given `akW γ s.ak` in `ownStepGhost`), not through `StepC`'s `AppOk`. This avoids the `StepC` and
  Antithesis changes, but still needs (a)'s two Spec edits.

**Stage 2, step 1: built (2026-11-30, seventh session; option (b) approved by the coordinator).** Commits `90ede0c340`
(1a: the field and its witnesses, no spec change) and the step-1b commit after it (the record and the two spec edits).

*Spec changes (ledger: the two 2026-11-30 T2 stage-2 entries).*
- **`raft.Step.spec`'s frames.** *Today (before):* `"%Hframe"` gave `NetFrame s s'` (so `s'.gh = s.gh`) at every append
  response while `s.lt = 0`; `"%Hxwframe"` listed `xw`, `xt`, `xs`, `xsrc` as the ghost fields that may move. *With:*
  `"%Hframe"` gives `NetFrame s { s' with gh := s.gh } ∧ s'.gh = { s.gh with ak := s'.gh.ak } ∧ (s'.gh.ak = s.gh.ak ∨
  (m.Type' = MsgAppResp ∧ m.From' ≠ id ∧ s.role = .leader ∧ s'.gh.ak = insert (m.From', s.term) s.gh.ak))`
  (`NetFrameAk id m s s'`, `AkFrame.lean`); `"%Hxwframe"`'s ghost equation adds `ak := s'.gh.ak` and its last conjunct
  is the same `ak` disjunction (`AkStep id m s s'`). *Why:* `raft.Step` records `(From, term)` in `NGhost.ak` before a
  leader steps a rejection or a non-zero acceptance from another node (F2's witness). *Risk:* every reader of the frames
  in raft (`RawNode` methods, `tickElection`/`tickHeartbeat`, the traced restatements) now goes back to `NetFrame` through
  `NetFrameAk.of_ne`/`.of_self`/`.netFrame`; no client outside raft reads them (full build). No law statement changed.
- **`stepLeader.spec`'s premise.** *Today:* none about `ak`. *With:* `m.Type' = MsgAppResp → m.From' ≠ id →
  (m.Reject' = true ∨ m.Index' ≠ W64 0) → (s.gh.ak !! (m.From', s.term)).isSome`. *Why:* F2 is kept by `stepLeader`'s
  code-level proof at `MaybeDecrTo`/`MaybeUpdate` (step 2). *Risk:* only `raft.Step`'s branches call `stepLeader`
  (`aka_tac`: the record, or vacuous by the type). **Deviation from the approved text:** `m.From' ≠ id` (here and in the
  frames' disjunct). Without it `Advance`'s own `MsgAppResp` at a leader would move `ak`, and `advFrame`/the `RawNode`'s
  `Advance` proofs (which need `s'.gh = s.gh`) would break; the leader's own `Progress` sends nothing, so F2 needs no record
  for it. The premise is weaker (fewer cases) and the frames stronger than approved.

*Internal.* `XtRec` (the append responses `raft.Step` records before) is now `m.Type' = MsgAppResp ∧ m.From' ≠ id ∧
((s.lt ≠ 0 ∧ s.gh.tr = none) ∨ (s.role = .leader ∧ m.Term' = s.term))`; `StepEnd.xtr`/`body_xt` give the body at
`{ s with gh := { s.gh with xt := Y, ak := A } }`. `raft.Step`'s X branch records `xt` as before, then `ak` (witness:
`isMessage_appResp_rej_ack` for a rejection, `isAcked_ackFrag` of `isMessage_appResp_acked` for an acceptance) with
`ownStepGhost_ak_record` (through the closing wand, as `xt`), `ownRaftPhysC_ak_record`, `stepGates_ak`; `dispatch_AppRespX`
runs at both records. The traced leader paths (`TracedRaftStepRecvLeadNA`, `LeadAccBundle`) take the body at the recorded
state (their lemmas read no ghost state); `IgnResp.not_xtRec`.

*Remaining (exact), steps 2-4 of the design above:*
2. F2 as a pure conjunct of `ownRaftPhys` (`InvRaftPhys.lean`; a sibling of `PrvalsOk`), over `s.gh.ak`: per tracked peer
   `v ≠ id` of a leader, `(s.gh.ak !! (v, s.term)).isSome ∨ (TermFrom s (uint.Z p.next) ∧ (p.state = .snapshot → TermFrom s 0)
   ∧ (p.state = .replicate → TermFrom s (uint.Z p.matched + 1)))` (the `Match ≠ 0` disjunct is not needed: a non-zero accept
   is recorded). Kept as listed in the design (reset, becomeLeader, log changes, SentEntries, MaybeUpdate/MaybeDecrTo (now
   with `stepLeader`'s premise), BecomeProbe/BecomeSnapshot, `initProgress` with the leader's last entry of its term).
   `ownRaftPhysC_ak_record` then must show F2 kept by a growing `ak` (monotone).
3. F3: `ReplSends` (NState level, over `s.gh.ak`) instead of `AppOk`/`SnapOk` (option (b): `PState`/`StepC` unchanged); the
   ghost `sendApps`/`win` steps take `akW γ s` from `ownStepGhost` (`xfW`'s third part) and build `msgF3` into `isMessage
   .app`/`.snap`. Then `isMessage_msgF3`.
4. Drop `MsgCarries`, `witE`'s fourth case and `cutWitV_cut`'s `□ ∀ m` hypothesis.

**Stage 2, step 2: the design corrected (2026-11-30, eighth session).** The step-1 list above ("F2 as a pure conjunct of `ownRaftPhys`, a sibling of `PrvalsOk` ... per tracked peer `v ≠ id`")
cannot be built as written. Three obstacles:

1. *A sibling conjunct cannot be given back through `switchToConfig`.* Its spec's `"Hback"` (Spec text, the wand the
   caller `applyConfChange` writes) takes `⌜PrvalsOk { s with progress := prs', prvals := pvs' }⌝` for **any** `pvs'` and
   returns `ownRaftPhysCV`. A sibling conjunct over `prvals` cannot be proved inside it. So F2 must either be part of
   `PrvalsOk` itself (its text in `Hback` unchanged, its meaning stronger, as `bootInit` in step 2b) or `Hback` must take
   it too (Spec text).
2. *F2 is false for the leader's own `Progress`, and `PrvalsOk s` cannot name the node.* The leader's own response
   (`Advance`'s; not recorded, step 1's `m.From' ≠ id`) runs `MaybeUpdate(n)` and, in `StateProbe`, `BecomeReplicate`
   (`Next := n + 1`), which can lower `Next` below old-term entries. Reachable: a leader removed without
   `StepDownOnRemoval` stays leader and, re-added, gets `initProgress` (`Match = 0`, `Next = max(lastIndex, 1)`,
   `StateProbe`). `PrvalsOk` has no `id` parameter (and its text is in `Hback`), so it can only exempt the node through the
   state, `v = s.lead`, which needs `s.lead = id` at a leader: false inside `becomeFollower` (next item).
3. *Any F2 over `s.term` is false at a leader inside `becomeFollower`.* `becomeFollower` calls `reset` with the role still
   `StateLeader`; `reset` stores the new term first (then `Vote`, then `lead := None`, then the `Visit`), each a sealed
   `ownRaftPhysCV` (`raft.wp_store_TermC`, ...). At the new term, a replicating peer's `TermFrom (Match + 1)` (entries of the
   *old* term) fails before the `Visit` resets it. `reset.spec` has no premise that says it runs at a leader only inside
   `becomeFollower`. The only thing `becomeFollower` does before `reset` is `r.step := stepFollower`; but `NState.stepfn`
   is a `GoFunc` from the context (`functions stepFollower []`), and `stepFuncOf .follower ≠ stepFuncOf .leader` is
   provable only through the generated `FuncUnfold` closure bodies (`stepFollower.impl`/`stepLeader.impl`, identical for
   their first lines), which no proof here does (untested whether `simp` can).

*Ways on (the lead's decision):*
- **(A) The `r.step` marker, if (3)'s inequality is provable.** Lemma `stepFuncOf_ne_leader : r ≠ .leader → stepFuncOf r
  ≠ stepFuncOf .leader` from `FuncUnfold` (`#(functions f []) = f.impl`, the two impls differ). Then, with no Spec text but
  three internal premises: `PrvalsOk s := s.role = .leader → ∀ v p, s.prvals !! v = some p → PrOkN … ∧
  (s.stepfn = stepFuncOf .leader → v ≠ s.lead → PrAk s v p)`, where `TermFrom s x := ∀ j t, x ≤ uint.Z j →
  plogTermAt s.logst.prev (sents ++ uents) j = some t → t = s.term` and `PrAk s v p := (s.gh.ak !! (v, s.term)).isSome ∨
  (TermFrom s (uint.Z p.next) ∧ (p.state = .snapshot → TermFrom s 0) ∧ (p.state = .replicate → TermFrom s (uint.Z
  p.matched + 1)))`; a sibling `HldOk id s := s.role = .leader → s.stepfn = stepFuncOf .leader → s.lead = id` (reads no
  `prvals`: `Hback`'s caller gives it back from the old state); premises `raft.reset.spec`: `s.role = .leader → s.stepfn ≠
  stepFuncOf .leader`; `raft.switchToConfig.spec`: F2 of `pvs` (under the same two guards); `raft.applyConfChange.spec`:
  the leader's last entry is of its term (for `initProgress`'s `Next = max(lastIndex, 1)`), from its callers' ghost
  (`campOwn`). F3 on `ReplSends` under the same guards, discharged by `raft.Step` (`NStateWf`, `HldOk`, `AppOk`'s
  `m.dst ≠ id`) before the ghost dispatch. `ownRaftPhysC_log_at`'s leader premise `logLast ≤` becomes "every term the new
  log has at an index is the old one's there or `s.term`".
- **(B) A ghost marker** `NGhost.bf` set by `becomeFollower` around `reset` (premise of `reset`: `s.role = .leader →
  s.gh.bf = true`). The dispatch then needs `bf = false` at `raft.Step`'s states: a `raft.Step.spec` premise and an
  invariant for its callers (`RawNode`'s), i.e. Spec text beyond step 1's kind.
- **(C) `switchToConfig`'s `Hback` takes an `id`-aware sibling** (Spec text): solves (1) and (2) only; (3) remains.
- **(D) F2 off the code level.** Rejected in the sixth session (`LeaderNonpropResultC` exposes `Next` only through
  `prvalsMatch`); it would need the code-level posts to expose `Next` (Spec text of `stepLeader`'s results).

Recommended: (A), after a one-file test of `stepFuncOf_ne_leader` on the VM; if it fails, the lead chooses between (B) and
(D). **Tested (same session): it holds**, in 0.2s each: `rw` the two `FuncUnfold.func_unfold` equations and `simp
[stepLeader.impl, stepFollower.impl] at e1` (resp. `stepCandidate`), axioms `propext`, `Classical.choice`, `Quot.sound`.
So (A) needs only the three internal premises (`reset`, `switchToConfig`, `applyConfChange`; raft's own callers only), the
kind the brief allows; building it.

**Step 2a: built (2026-11-30, eighth session).** `HldOk` and the window, before F2 itself (no `PrvalsOk` change yet):
- `Defs.lean`: `stepFuncOf` moved before `PrvalsOk` (section `step_func`); `HldOk id s`, `HldOk.of_fields`/`.not_leader`;
  `stepFuncOf_ne_leader` (section `step_func_ne`, under the package's `Assumptions`).
- `InvRaftPhys.lean`: `"%Hhld" ∷ ⌜HldOk id s⌝` after `"%Hlq"`; the last premise of `ownRaftPhysCV_intro`,
  `ownRaftPhysCVW_intro`, `ownRaftPhys_intro_trk`; `phys_pure` tries `Hhld`. Store lemmas: `wp_store_leadC (Hhl : s.role =
  .leader → s.stepfn = stepFuncOf .leader → v = id)`, `wp_store_stepC (Hhf : s.role = .leader → f = stepFuncOf .leader →
  s.lead = id)`, `wp_store_stateC (Hhs : ro = .leader → s.stepfn = stepFuncOf .leader → s.lead = id := by intro h; cases h)`.
- **Spec premises** (ledger, the 2026-11-30 T2 step-2a entry): `raft.reset.spec`: `(s.role = .leader → s.stepfn ≠ stepFuncOf
  .leader)`; `stepFollower.spec`: `s.role ≠ .leader` (last premise; `stepFollower` stores `lead := m.From` in three arms).
  Callers: the `becomeX` and `raft.Step`'s 24 `stepFollower` applications (one tactic: the dispatch's `Hrole`, or the
  state after `becomeFollower`); `stepFollower.untracedTriple` restates it.
- *Tactic fact:* a store lemma's premise that mentions the state must be given as a `by` block (`(Hhl := by intro h hf; exact
  …)`), not a `fun`: the `fun` is elaborated before `wp_apply` unifies the state and pins it to the wrong one.

**Step 2b: in progress, not built (2026-11-30, eighth session).** Work saved on the local and pushed branch
`raft-tier2-t2-wip/2026-11-30` (commit `263c5a2505`, on top of step 2a; does not build). Rebase it onto this branch and
continue. What it holds:
- `Defs.lean` (section `prvals_ok`, now with `[GoGlobalContext] [GoSemanticsFunctions]`; the rest in `prvals_ok2`):
  `TermFromL ls T x` (`.mono`, `.past` (needs `LogNoWrap`), `.kept`, `.zero`), `TermsKept T ls ls'` (`.of_eq`, `.app` for an
  append of `T`-entries), `PrAk s v p` (`.next_ge`, `.fields`, `.sentEntries`, `.becomeSnapshot`), `PrAkOk s`,
  `PrvalsOk s := (bound) ∧ PrAkOk s` with `.of_fields` (defaulted `ht hf hd`, and `hak` conditional on a leader stepping as
  one), `.insert` (new `Ha`), `.mono_log` (new `Hk`), `.lookupAk`, `.ak_grow`; `ResetPr.prAk` (section `prvals_ok3`).
- `InvRaftPhys.lean`: `wp_store_leadC`/`_stepC` premises now `… → False` (not a leader stepping as one), `wp_store_TermC`
  (and `raft.wp_store_Term`) take the same `Hpt`, `wp_store_stateC` takes `Hpa` (F2 at the new role); the log accessors
  (`_log_at`, `_snp`, `_atW`, `CVW_log_at(Q)`, `ownRaftPhys_log_at`) take `⌜s.role = .leader → s.stepfn = stepFuncOf .leader →
  TermsKept s.term s.logst ls'⌝` after the `logLast` one; `ownRaftPhysC_view` takes it with `g.ak = s.gh.ak`; `pr_upd` returns
  and takes `PrAk` of `to` (pattern `⟨%Hok, %Hak, %Hnw, …⟩`); `ak_record` by `ak_grow`. InvRaftPhys checks (lean-check).
- Patched: `reset` (window), `becomeLeader` (`ResetPr.prAk`; self insert exempt), `appendEntry` (main and RaftNoAx's own:
  `TermsKept.app`), `maybeSendAppend` (`sentEntries_ak`, SentCommit), `sendHeartbeat`, the same-log give-backs
  (`TermsKept.of_eq`: Bootstrap, RawNodeApiLinked, appliedTo, handleHeartbeat, InvRawnode ×2, loadState, restore, maybeCommit).
- **Spec premise (internal, no caller):** `raft.loadState.spec` gains `s.role ≠ .leader` (its term store; only `Link` uses the
  spec, `newRaft` proves `loadState` inline). Ledger entry still to write.

*Left for step 2b (from the last full build's errors, main tree; RaftTla/RaftNoAx/KvRaft follow):*
1. **`maybeSendSnapshot` needs a premise, and the snapshot conjunct must change.** `BecomeSnapshot(i)` keeps F2 only if the
   snapshot's index `i ≥ Next - 1`, which the spec does not say. Two callers in `maybeSendAppend`: (a) `term(Next-1)` failed:
   `Next - 1 < prev.index ≤ i`; (b) `entries(Next)` returned `ErrCompacted` (D19i: the *storage* compacted past `Next`; `Next`
   may be above `prev.index`), so `i ≥ Next` comes from the storage's snapshot. So replace `PrAk`'s snapshot clause
   `TermFromL … 0` by `TermFromL … (uint.Z p.pendingSnapshot + 1)` (`BecomeProbe` from `StateSnapshot` sets `Next = max(Match,
   Pending) + 1 ≥ Pending + 1`), drop `TermFromL.zero`/the current `PrAk.becomeSnapshot`, and give `maybeSendSnapshot.spec` a
   premise that its snapshot is at or past `Next` (the vocabulary `raftLog.snapshot`'s post and `storPast` offer; F3's `.snap`
   needs `i ≥ Next` too, for the snapshot's term).
2. `stepLeader/Rest.lean` (the `Progress` helper at line ~116 over `pr_upd`, and every arm: `MaybeUpdate`/`BecomeReplicate`
   (recorded, or the probe shortcut at `Next = Match + 1`), `MaybeDecrTo` (recorded), `BecomeProbe` (from replicate:
   `TermFromL (Match + 1)`; from snapshot: the clause of item 1), `MsgSnapStatus`, `MsgUnreachable`, `MsgHeartbeatResp`), and
   RaftNoAx's own `stepLeader.lean`/`stepLeader/MsgProp.lean`.
3. `switchToConfig` (premise: F2 of `pvs`) and `applyConfChange` (premise: the leader's last entry of its term, for
   `initProgress`'s `Next = max(lastIndex, 1)`), and their callers (`RawNode.ApplyConfChange`, `node.run`(`_gated`),
   `Bootstrap`, the traced ones), which derive it from the ghost state.
4. The log give-backs not yet patched: `handleAppendEntries` (228, 245: a follower, `fun h => absurd …`),
   `appliedSnap` (141, `CVW_log_at`), `MsgStorageAppendResp` (4 sites), `TracedRaftStep`, `TracedRawNodeAdvance` (`_snp`).
5. Then regenerate the copies, full build, the ledger entries (`loadState`, `maybeSendSnapshot`, `switchToConfig`,
   `applyConfChange`), commit.

*Steps 3 and 4 unchanged from the plan above* (F3 on `ReplSends` under the two guards, discharged in `raft.Step` by `NStateWf`,
`HldOk` and `AppOk`'s `m.dst ≠ id`; `msgF3` in `isMessage .app/.snap`; then the elimination).

**Step 2b: stopped for a decision (2026-11-30, ninth session).** The WIP is branch `raft-tier2-t2-wip2/2026-11-30` (the
eighth session's `263c5a2505` cherry-picked onto `232eecd4b9`, plus: `PrAk`'s snapshot clause `TermFromL … (pendingSnapshot +
1)`, `PrAk.becomeSnapshot` restated with `uint.Z p.next ≤ uint.Z i + 1`, `TermFromL.zero` dropped, `PrAk.next_ge`/`.fields`
taking `pendingSnapshot` kept, `PrAk.sentEntries` fixed). `Defs.lean` and `InvRaftPhys.lean` check (lean-check on the VM);
nothing else is patched yet (the list above stands). The eighth session's branch is kept until its content lands here.

*The blocker: F2 as a pure predicate of the log is false on the snapshot paths.* Item 1's plan (snapshot clause `TermFromL
(PendingSnapshot + 1)`) does not survive `MsgSnapStatus` with `Reject`: `PendingSnapshot = 0; BecomeProbe()` puts `Next =
Match + 1`, and an unrecorded peer has `Match = 0` (only a recorded acceptance raises it), so F2 then needs `TermFromL … 1`:
every term the log has from its base on is the leader's. The eighth session's clause `TermFromL … 0` says that, and holds
when `term(Next - 1)` fails *below the log's base*, but not on the two D19i paths, where the failure is the *storage's*
compaction (`storPast storage Next`: `term`'s in-range error, `entries`' `ErrCompacted`) with `Next > prev.index`: the log
may hold older-term entries between its base and `Next`. Reachable: a peer added by `applyConfChange` (`Next = lastIndex`)
after the application compacted the storage to `fl = lastIndex`, beyond the log's base; a snapshot (index `≥ lastIndex`,
the leader's term); a failed `ReportSnapshot`; now `Next = 1`, and the log's entries `prev.index+1 .. lastIndex-1` may be of
older terms. The Go code never sends them (the storage stays compacted, `term`/`entries` keep failing, it sends a snapshot
again), so F3 holds of Go; but F2 must know the storage's compaction to say so, which `PrvalsOk` (pure, and handed whole
through `switchToConfig`'s `Hback`) cannot. The same knowledge is what `maybeSendSnapshot` needs to put its snapshot at or
past `Next` on these paths (F2's `BecomeSnapshot`, and F3's `.snap` `logterm = term`): `raftLog.snapshot`'s post says only
`prev.index ≤ index`; the storage's `Snapshot` gives `c ≤ index` for `storCompacted c`, which `raftLog.snapshot` does not pass
on. That is a post change of `raftLog.snapshot.spec` (and, for a pending snapshot, `raftLog.entries.spec`'s `ErrCompacted`
disjunct gaining `ls.snap = none`, or an invariant giving it): Spec text beyond a premise, so not done.

*Ways on (the lead's decision):*
- **(A) A pure compaction mark in the ghost state.** `NGhost.cmp : w64`, `ownRaftPhys` holding `storPast s.logst.storage
  (uint.Z s.gh.cmp)` (persistent); `maybeSendAppend` raises it on the two D19i paths (a ghost step: the posts of
  `maybeSendAppend`/`maybeSendSnapshot` and their callers' frames gain `cmp`: Spec text); F2's clauses use `TermFromL …
  (max x cmp)`; F3 at `maybeSendAppend` needs that a read below `cmp` fails (a law of the storage contract: `storCompacted c`
  against a successful `term`/`entries` below `c`, to check), and `raftLog.snapshot`'s post its `c ≤ index`.
- **(B) Let F3 accept committed entries.** `msgF3 .app` also holds when every entry not of `m.term` is at or below the
  leader's commit (`commitIn`), and `witE` gains the matching case (a committed entry cannot diverge): T1's/stage 1b's
  vocabulary (`witE`, `cutWitM`, the lag cut laws' `cutWit`), not raft's specs. F2's clauses then read `TermFromL … (max x
  (committed + 1))`: the D19i paths have `Next ≤ fl ≤ committed`, so they keep it, and `MsgSnapStatus` too. `.snap` still
  needs the snapshot at or past `Next` (`raftLog.snapshot`'s `c ≤ index`, a post change), or `msgF3 .snap` the same
  committed case (the snapshot is committed: `SnapOk`), with no Spec change.
- (C) Exempting the snapshot state from F2 is not viable: a snapshot to an unrecorded peer is sent (the example above).

**Step 2b under option (B) (2026-11-30, ninth session, continued; the lead chose (B)).** On `raft-tier2-t2-wip2/2026-11-30`
(does not build yet). Done:
- `Defs.lean`: `TermFromC ls T x := TermFromL ls T (max x (committed + 1))` (`.mono`, `.past`, `.of_le`, `.kept`);
  `TermsKept` now also says the commit index is not lower (`.of_eq`/`.app` take it as a defaulted `hc`); `PrAk` over
  `TermFromC`, its snapshot clause `TermFromC … 0` (all above the commit index); `PrAk.becomeSnapshot` takes `Next ≤
  committed + 1`; new `PrAk.becomeProbe` (from replicate or snapshot, given `PrOk`, `LogNoWrap`) and
  `PrAk.becomeReplicate_eq` (`Next = Match + 1`).
- `InvRaftPhys.lean`: `ownRaftPhysC_hld` (reads `HldOk`); `ownRaftPhysC_pr_upd`'s `PrAk` guard is `to ≠ id` (not `to ≠
  s.lead`; it converts through `HldOk`).
- **Spec premise (internal; only caller `maybeSendAppend`):** `raft.maybeSendSnapshot.spec` gains `(∀ p, s.prvals !! to =
  some p → uint.Z p.next ≤ uint.Z s.logst.committed + 1)`. *Today:* none. *With:* the peer's `Next` at most past the commit
  index. *Why:* `BecomeSnapshot` keeps F2. *Risk:* `maybeSendAppend` proves it on both fallbacks (`Next - 1` below the
  base, or below the floor: `term`'s iff, `entries`' `ErrCompacted`, `ownRaftLog_fl`/`_committed`). Ledger entry to write.
- Patched and building: `restore`, `maybeCommit`, `handleHeartbeat` (`plogCommitTo_ge`), `handleAppendEntries` (follower),
  `maybeSendSnapshot`, `appliedTo`, `MsgStorageAppendResp` (`logStableTo_termsKept`, new in `InvReadylog`), `InvRawnodeReady`
  (`ownRaftPhysReady`'s `Hclose` takes the view's `TermsKept ∧ ak` premise, `%H6b`), `TracedRaftStep` (`StepNodeOk` moved
  to a section with `[GoGlobalContext] [GoSemanticsFunctions]`: `PrvalsOk` now takes them; any statement using it outside
  such a section hits "typeclass instance problem is stuck").
- `stepLeader/Rest.lean`: `ownRaftPhys_pr_at` threads `PrAk` (guard `to ≠ id`), a `prak` macro (`Hak`, `.fields`, or
  `.inl (Hrec Hne)`), the `MsgUnreachable`/`MsgSnapStatus` arms use `PrAk.becomeProbe`.

*Left (from the last `lake build Proof.go_etcd_io.raft.v3.Link`, main tree):*
1. `stepLeader/Rest.lean`: 525-526 (`MsgSnapStatus` reject: the `.fields` of the cleared `pendingSnapshot`), and the
   `MsgAppResp` arms (1628 `MaybeUpdate`, 1653, 1667/1717 `BecomeReplicate`, 2258 `MaybeDecrTo`, 2282 `BecomeProbe`): add
   to the `MsgAppResp` lemma a hypothesis `Hrec : m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) → (s.gh.ak !!
   (m.From', s.term)).isSome` (passed by `stepLeader.lean` from `stepLeader.spec`'s step-1 premise) and give each arm
   `.inl (Hrec …)`; an acceptance at `Index = 0` (unrecorded) changes nothing but the probe shortcut (`becomeReplicate_eq`).
   Then RaftNoAx's own `stepLeader.lean`/`stepLeader/MsgProp.lean`.
2. `raft__maybeSendAppend.lean` 598, 641, 651: the `SentEntries`/give-back sites after `pr_upd`'s new guard `to ≠ id`.
3. `raft__switchToConfig.lean` 175 (`Hback`'s `PrvalsOk`: the premise "F2 of `pvs`" to add, internal) and
   `applyConfChange` (`initProgress`: the leader's last entry of its term), their callers.
4. The view's new premise (`TermsKept ∧ g.ak = s.gh.ak`, `%(fun _ _ => ⟨TermsKept.of_eq rfl rfl, rfl⟩)` or from the
   `Ready`'s log change) at `InvNodeRun.lean` 127/509, `RawNode__acceptReady.lean` 836, `RawNode__HasReadyAbs.lean`
   250/258; `RawNode__Bootstrap.lean` 422, `raft__appliedSnap.lean` 166, `TracedRaftStepRecvLeadAccGates.lean` 69 (to read).
5. Then the modules downstream of these (not yet tried), the copies (`etc/gen-raft-tla.py`, `etc/copy-part.py`), full build,
   the ledger entries (`loadState`, `maybeSendSnapshot`, `switchToConfig`, `applyConfChange`), steps 3 (F3 with the committed
   case: `msgF3 .app/.snap` and `witE`'s case, per the lead) and 4.

**Step 2b: built (2026-11-30, tenth session).** On `raft-tier2-t2-wip2/2026-11-30`; a full `lake build` succeeds (32546
jobs, VM), no axiom or `sorry` added. The list above, done:
1. `stepLeader/Rest.lean`: the `MsgSnapStatus` reject arm (`PrAk.fields` at the cleared `pendingSnapshot`, then
   `becomeProbe`); `wp_stepLeader_appresp` takes `HrecA : m.From' ≠ id → (m.Reject' = true ∨ m.Index' ≠ W64 0) →
   (s.gh.ak !! (m.From', s.term)).isSome` (passed by `stepLeader.lean` and RaftNoAx's own copy from `stepLeader.spec`'s
   step-1 premise): `MaybeUpdate` by `prAk_maybeUpdate` (index `0` changes nothing, else recorded), the probe arm's
   `BecomeReplicate` recorded or `PrAk.becomeReplicate_eq` (the shortcut), the snapshot arm's `BecomeProbe; BecomeReplicate`
   by the new `PrAk.of_snapshot` (an unrecorded snapshot peer has the term everywhere above the commit index), the reject
   arms recorded.
2. `maybeSendAppend`: `sentEntries_ak`'s guard `to ≠ id`.
3. **Spec premises (internal; ledger: the two 2026-11-30 step-2b entries).**
   - `raft.switchToConfig.spec`: `(s.role = .leader → s.stepfn = stepFuncOf .leader → ∀ v p, pvs !! v = some p → v ≠ s.lead →
     PrAk s v p)`. *Today:* only the new values' bounds (`PrOkN`). *With:* F2 of the new values. *Why:* `"Hback"` takes
     `PrvalsOk`, which holds F2. *Risk:* callers are `applyConfChange` (`PrKept.prAk`) and `appliedSnap` (a follower).
   - `raft.applyConfChange.spec`/`.specU`/`.specS` and `raft.applyConfChange.tracedSpec`: `(s.role = .leader → LastTermOk
     s.logst s.term)` (new `Defs.lean` predicate: the log's term at its last index is `T`). *Today:* none. *With:* a leader's
     last entry is of its term. *Why:* `initProgress` puts a new peer's `Next` at the last index. *Risk:* callers
     (`RawNode.ApplyConfChange`, `wp_applyConf_dyn`, `wp_rn_raft_applyConfChange`, `TracedNodeRun`'s `_g`) read it off
     `campOwn` (`ownLogGhost_leader_lastTerm`, `ownRaftGhost_leader_lastTerm`, `ownRaftGhost_lastTermN`,
     `ownStepGhost_lastTerm`) with `ownRaftPhysC_lastTerm`/`ownRaftPhys_lastTerm` (`LastTermOk.of_plogLast`, the log
     well-formed); `Bootstrap` is a follower. Nothing outside raft and its copies uses these specs.
   - (Earlier, now in the ledger too) `raft.loadState.spec`: `s.role ≠ .leader`; `raft.maybeSendSnapshot.spec`: `(∀ p,
     s.prvals !! to = some p → uint.Z p.next ≤ uint.Z s.logst.committed + 1)`.
4. The view's premise at `InvNodeRun` (×2), `RawNode__acceptReady`, `RawNode__HasReadyAbs`, `TracedRawNodeAdvance` (×2,
   `_snp`), `RawNode__Bootstrap` (×2, `log_at`), `appliedSnap`. `LeadAcc` (`TracedRaftStepRecvLeadAccGates`) now holds
   `PrvalsOk`'s bounds only (its F2 half reads `NGhost.ak`, which `raft.Step` records before the step, so `LeadAcc s m`
   no longer transports to the recorded state).
5. Copies regenerated (`etc/gen-raft-tla.py`, `etc/copy-part.py`); ledger entries written.

*Remaining (exact):*
- **Step 3: F3 with the committed case.** `msgF3` (`Protocol/GhostState.lean:3887`): `.app` becomes `⌜∀ e ∈ m.entries,
  e.Term' = m.term ∨ uint.Z e.Index' ≤ uint.Z m.commit⌝ ∨ ∃ i, ackFrag γ m.dst m.term i` (the certificate is
  `isMessage .app`'s own `commitIn γ (fp ++ l) m.commit m.term`); `.snap` holds of every snapshot message already
  (`isMessage .snap` has `commitIn γ (fp ++ l) m.index m.term`), so its committed case needs no new data. `witE`
  (`:3903`) gains the matching case in its third component, `commitIn γ X f.index' L'` (`f` at or below `L'`'s commit).
  *Finding (not yet designed):* `cutWitM`/`cutWit` (`Protocol/EnterCutLag.lean:68`, `:789`) have no such case for an entry:
  their entry clause is `L' = S0.term ∨ L' ≤ f.term'`, which a committed entry of an older term fails; so
  `cutWitV_cut` cannot pass a committed witness on without a committed case in `cutWit` and a new branch in the cut core
  (`raft_cut_coreLag` and the "history through the witness" lemma after `cutWit`). That is T1's/stage 1b's vocabulary,
  internal (no Spec or `Api`/`Linked` mentions `cutWit`), but a proof change of the cut core, to design first. Then
  `isMessage_msgF3`: F3 of every message, from `maybeSendAppend`'s send (`ReplSends`/`AppOk` with `PrAk` of the peer: an
  unrecorded peer's entries from `Next` on are of the term above the commit index; `msgF3`'s `.app` from that, with the
  message's `commit = committed`), under the two guards (`HldOk`, `NStateWf`, `AppOk`'s `m.dst ≠ id`), discharged in
  `raft.Step` before the ghost dispatch.
- **Step 4:** drop `MsgCarries`, `witE`'s fourth disjunct and `cutWitV_cut`'s `□ ∀ m, isMessage γ m -∗ msgF3 γ m`
  hypothesis (`witDis_elim` goes).
- Then merge into `raft-tier2-t2/2026-11-30`, delete the WIP branches (`-wip`, `-wip2`, remote and local), gates, push;
  `notes/STATUS.md`.

**Step 3: stopped before any code (2026-11-30, eleventh session).** The lead's decision: `cutWit`/`cutWitM` gain a committed
case (the first new entry at or below the witnessing leader's commit, with its `commitIn`), and the cut core gains a branch.
Nothing is built: the head is still `09ac56c05c`. Two findings come first.

*Finding 1: the committed case breaks `durPers`'s `hist` at a lag cut.* The scenario below is reachable in raft:
- Node `n` holds `g` at `x` from leader 3, its durable `S0.term = 3`, and has acknowledged `(3, i)` with `i ≥ x` (entered).
- Leader 6 is elected without `n`. Its log holds `f` (term 2) at `x`, and it commits `f` at term 6.
- Leader 6 sends `n` an `MsgApp` whose first new entry is `f`. That is F3's committed case: `f` is below `m.commit`, and `n`
  has no acknowledgement at 6.
- `n` writes `f` and crashes before the hard state (#66). The cut is `k = 1`, so `lagOf` raises the term only to the log's
  last term (2), and `Tk = 3`.

`durPers` of the cut state then needs `hist γ FH 3 i B` with `B = bndD` (3 or 4). At `j = x`, `FH` has `f`:
- the agreement disjunct needs an `okL` log with `f` at `x`. Leader 6 is not below `B`. A `cq` exists only at term 6, and
  `okL` admits a `cq` only *below* the acknowledgement's term (3). The boot log does not hold `x`;
- the divergence disjunct needs two `okL` logs that differ at some `j' ≤ x`. Leader 3's log (`g` at `x`) is the only one
  admissible.

So `hist` fails and `durPers_cutLag_core` cannot be proved with the committed case. `hist_wit` needs `L' < B` (okL's first
case), and the committed case exists exactly for `L' > Tk`. *Ways on (the lead's decision):*
- (i) Widen `okL`'s second case to a `cq` at any term (a committed log explains any acknowledgement). This changes T1's
  core invariant (`hist`/`okL`, `Protocol/Ghost.lean:3602`), which vote and leader-completeness proofs read. Its soundness
  there (leader completeness used circularly?) needs checking first.
- (ii) Another witness for the committed case (none found: the committing leader `t` has `t ≤ L'`, which can also be
  `≥ B`).
- (iii) Accept that F3's committed case is out, and make F2 strong enough that the uncommitted older-term entries go only to
  recorded peers. Option (B) of step 2b was chosen precisely because this fails on the D19i paths.

*Finding 2: `isMessage_msgF3` is not an unfold.* `msgF3 .app` (with or without the committed case) cannot be derived from
`isMessage .app`:
- a new leader's log may hold uncommitted older-term entries, and after a rejection it sends them;
- the `ackFrag` disjunct comes from the leader's `NGhost.ak`, which is code state.

So F3 must reach the ghost `sendApps`/`win` steps (`replOk_message`, `ownRaftGhost_step_send_apps`/`_win`) from
`ReplSends`. Those steps are entered through `StepC`/`StepR` derivations (`ownRaftGhost_stepC`, `RefinementDyn`), which see
only `PState`s, and `PState` has no `ak`. Ways on:
- (a) `StepC`/`StepR`/`StepCF`'s `sendApps`/`win` gain a premise `∀ m ∈ ms, m.ty = .app → (∀ e ∈ m.entries, e.Term' =
  m.term ∨ uint.Z e.Index' ≤ uint.Z m.commit) ∨ (s.ak !! (m.dst, m.term)).isSome`. This needs `PState.ak` (`toPState`'s
  `ak := s.gh.ak`). `ownRaftGhost` or the dispatchers must take `akW` of it. The posts that state `StepCD (toPState s) …
  (toPState s')` across `raft.Step`'s record then see `ak` move, the earlier blocker (sixth session).
  `HarnessCountable`/`RunClusterBase` (Antithesis) follow.
- (b) Carry F3 on the network instead: `isRaftMsg` (ApiVocab, exported vocabulary) gains the clause from the sender's
  `akW` at the `Ready` (the `xtW` precedent), and the receive dispatchers take it beside `isMessage`. This is an exported
  vocabulary change, so it needs approval.
Either is several files and full builds.

**Option (A) with route (b): design and estimate (2026-11-30, twelfth session; the coordinator's decision). Nothing
built; stopped after the estimate (over two helper sessions).** The head's code is still `09ac56c05c` (option (B)'s
step 2b, green).

*(B) withdrawn.* Finding 1 (above) is a counterexample to F3's committed case: a node that holds `g` (term 3) at `x`, has
acknowledged `(3, i ≥ x)`, receives from leader 6 an `MsgApp` whose first new entry `f` (term 2, committed at 6) is below
`m.commit`, writes it and crashes before the hard state; the lag cut's `durPers` needs `hist γ FH 3 i B` at `j = x`, and
no `okL` log of a term below `B` holds `f` there, nor do two admissible logs diverge at or below `x`. So the committed
case cannot enter `cutWit`, and option (B) (F2 above the commit index, `msgF3`'s committed case) is unsound for the lag
cut. To revert or replace, at the start of (A) (ledger: "option (B) withdrawn"):
- `Defs.lean`: `TermFromC` and its lemmas (`.mono`, `.past`, `.of_le`, `.kept`) become `TermFromK ls T k x :=
  TermFromL ls T (max x k)` (below); `PrAk`'s three clauses read `TermFromK … s.gh.cmp`; `PrAk.becomeSnapshot`
  (premise `Next ≤ committed + 1`), `PrAk.becomeProbe`, `PrAk.of_snapshot` and `PrAk.becomeReplicate_eq` are restated
  over `cmp` (the snapshot clause `TermFromK … cmp 0`, i.e. from `cmp` on); `TermsKept`'s commit conjunct (added for
  `TermFromC`) is dropped if nothing else reads it (`plogCommitTo_ge`, `logStableTo_termsKept`'s `hc` then go).
- `raft.maybeSendSnapshot.spec`: its premise `(∀ p, s.prvals !! to = some p → uint.Z p.next ≤ uint.Z s.logst.committed + 1)`
  is replaced by `(∀ p, s.prvals !! to = some p → uint.Z p.next ≤ uint.Z s.gh.cmp)` (below).
- `stepLeader/Rest.lean`'s `MsgSnapStatus`/`MsgAppResp` snapshot arms (`PrAk.of_snapshot`, `becomeProbe`) follow the
  restated lemmas. No other (B)-only lemma exists (`git grep TermFromC`: `Defs.lean` only).

*(A), the compaction mark.* `NGhost.cmp : w64 := 0` (not in `PState`: `toPState` ignores it; `StepC`/`PState`/`Sim/`
untouched, Condition 3). `ownRaftPhys` gains `"#Hcmp" ∷ storPast s.logst.storage (uint.Z s.gh.cmp)` (persistent; γ-free).
F2 (`PrAk`) counts from `max x cmp`: an unrecorded peer has the leader's term at every index `≥ max Next cmp` (resp.
`max (Match+1) cmp` in replicate, `cmp` in snapshot). Raising `cmp` only weakens F2, so a raise keeps it.
- *Raised* by `maybeSendAppend` on its three fallbacks: `term(Next-1)` failing below the base (`ownStorage`'s
  `storCompacted prev.index`, so `cmp := max cmp prev.index ≥ Next`), `term`'s in-range error (`storPast Next`), `entries`'
  `ErrCompacted` (`storPast Next`). On each, `Next ≤ cmp` after the raise, so `TermFromK cmp Next` gives `TermFromK cmp 0`,
  the snapshot clause, at `BecomeSnapshot`. A later `MsgSnapStatus` reject (`Next = Match + 1 = 1`) keeps `TermFromK cmp
  1` (risk 5, the case (B) was for).
- *Used* by F3 at `maybeSendAppend`'s send: `term(Next-1)` and `entries(Next)` succeeded, so (the storage law below)
  `cmp ≤ Next - 1`, hence `max Next cmp = Next` and every entry sent is of the term or the peer is recorded. At
  `maybeSendSnapshot`: the snapshot's index `i ≥ cmp` (`raftLog.snapshot`'s new post) and `cmp ≥ Next`, so the log's term
  at `i` is the leader's (`.snap`'s `logterm = term`).
- *The storage law* ("a read below the compaction point fails"): the contract's `HTerm`/`HEntries` take, for any `c`,
  `storCompacted st c`, and their success disjunct gains `c ≤ uint.nat i0` (resp. `c < uint.nat lo`). Condition 1 below.

*Spec text changes of (A), each Today/With/Why/Risk (ledger entry before each edit):*
1. `isStorageP` (`InvStorage.lean`; the API's `isStorage γ id st` is it at raft's names). *Today:* `HTerm`'s success says
   only the term; `HEntries`' only the entries. *With:* both take `storCompacted st c` (any `c`; `storCompacted_zero` for
   today's callers) and the success disjunct adds `c ≤ uint.nat i0` (`HTerm`), `c < uint.nat lo` (`HEntries`). *Why:* F3
   at `maybeSendAppend` (a read that succeeds is above what the leader knows is compacted). *Risk:* strengthens an
   exported contract every storage proves; all four provers are `MemoryStorage`-based and the law follows from its code
   (Condition 1); the derived `isStorageWith`/`isStorage_of_V` follow.
2. `MemoryStorage.Term.spec`, `MemoryStorage.Entries.spec`. *Today:* the same posts as the contract's. *With:* a premise
   `memCompacted γs c`, the success disjunct adding `c ≤ i0` / `c < lo`. *Why:* (1)'s proof. *Risk:* proved over the real
   code: `memCompacted γs c` is a lower bound of the lock's `monoNatAuthOwn γs.cp 1 offset`, and `Term`/`Entries` return
   `ErrCompacted` at `i < offset` / `lo ≤ offset` (`storage.go:150`, `:174`).
3. `raftLog.term.spec`, `raftLog.entries.spec` (and `raftLog.slice.spec` if `entries` reaches the storage through it):
   *Today:* success gives the term/entries, failure in range `storPast (i+1)`. *With:* a premise `storPast ls.storage k`
   and the post `err = nil → k ≤ uint.Z i` (`entries`: `k < uint.Z lo`). *Why:* (A)'s use at `maybeSendAppend`. *Risk:*
   every other caller passes `k = 0` (`storPast` of `storCompacted_zero`): mechanical, about 30 call sites in raft.
   `raftLog.snapshot.spec`: *Today:* `prev.index ≤ index`. *With:* a premise `storPast ls.storage k` and `k ≤ index` in the
   post (from `HSnapshot`'s `c ≤ index`). *Why:* `.snap`'s F3 and `BecomeSnapshot`. *Risk:* one caller (`maybeSendSnapshot`).
4. `raft.maybeSendAppend.spec`, `raft.maybeSendSnapshot.spec`, `raft.sendAppend.spec`, `raft.bcastAppend.spec`: *Today:*
   the post's state is `{ sendMsgs s ms with prvals := pvs }` (ghost unchanged). *With:* `{ sendMsgs s ms with prvals :=
   pvs, gh := { s.gh with cmp := k } }` with `uint.Z s.gh.cmp ≤ uint.Z k` (and `maybeSendSnapshot`'s (B) premise replaced as
   above). *Why:* the raise. *Risk:* every caller's post that fixes the state (next item).
5. The callers' frames: `stepLeader.spec`'s `LeaderStepResultC`/`LeaderNonpropResultC` (`Defs.lean`/its Spec), the
   candidate's win (`stepCandidate.spec`), `raft.switchToConfig.spec`/`raft.applyConfChange.spec` (+`.specU`, `.specS`,
   `.tracedSpec`: the leader branch sends), `raft.Step.spec`'s `"%Hframe"`/`"%Hxwframe"` (`NetFrameAk`, `AkStep`: the ghost
   equation adds `cmp := s'.gh.cmp`, monotone), and the internal `advFrame` (a leader's own `MsgAppResp` in `Advance` can
   `bcastAppend`). *Today:* `s'.gh` fixed but for `ak`/`xt`/…. *With:* `cmp` may grow. *Why:* (4). *Risk:* readers in raft
   only (RawNode methods, ticks, traced restatements; step 1's `NetFrameAk` path); no client reads them (step 1's grep).

*(b), F3 on `isRaftMsg` (the `xtW` precedent, `140481caa2`).*
- Sender: an outbox clause beside `XQOk`'s `xt` clause, pure over `s.gh.ak`: every queued `.app`/`.snap` message `m` has
  `(∀ e ∈ m.entries, e.Term' = m.term)` (resp. `m.logterm = m.term`) or `(s.gh.ak !! (m.dst, m.term)).isSome` (stable as
  `ak` grows). `raft.send`'s `SendOk` gains the matching case (text unchanged, meaning stronger, as `bootInit` in 2b; its
  callers: `maybeSendAppend`/`maybeSendSnapshot` prove it from F2 and (A); every other type vacuous). The `Ready`
  (`RawNode__ReadyAbs`, as `ownRawNodeReadyS_xcerts`) turns it into `msgF3` with `akW`.
- `isRaftMsg` (`ApiVocab.lean`, exported; the approved change) gains a last conjunct `□ msgF3 γ (abstraction)` (`True` but
  for `.app`/`.snap`). *Today:* no F3. *With:* F3. *Why:* the receiver's `durWit_accept`/`_restore` (F4 needs it).
  *Risk:* the readers that destructure `isRaftMsg` (Condition 2).
- Receiver: `stepIn_intro_impl` passes it into `stepP`/`netP` (`InvNodeChan.lean`, internal); `RawNode.Step.spec` and
  `raft.Step.spec` gain `"#Hf3" ∷ □ (∀ ty, ⌜mtypeOf … = some ty⌝ -∗ msgF3 γ (absMsg ty …))` (Spec text, raft-internal callers:
  `node`'s loop, the traced receive, `TracedUntracedRaftStep`); the dispatchers pass it to `ownRaftGhost_step_app_accept`/
  `_snap_restore`, whose `durWit_accept`/`_restore` then produce `witE`'s F3 disjunct directly.
- Step 4 as planned: drop `MsgCarries`, `witE`'s fourth case, `cutWitV_cut`'s `□ ∀ m, isMessage γ m -∗ msgF3 γ m`.

*Condition 1 (checked): every `Storage` implementation proves the law from code.* The `StorageModel` instances and the
contract proofs: `memStorageModel`/`memStorage_isStorageP` (`MemstorageInstance.lean`, main and RaftNoAx's; used by the
server's `NodeStart.lean` (`memStorage_isStorageT`), `InvRestart.lean`, raft's `Results`); Antithesis' `antStorageModelNC`/
`antStorage_isStorage` (`AntStorageStart.lean`; its `storCompacted` is `c = 0` or any attached `MemoryStorage`'s, but
`antStorCompactedNC_zero` makes it `0` under `⊤`, so the law is trivial); kvraft's `kdStorageModel`/`kdStorage_isStorage`
(`KvRaft/…/kvraft/KdStorage.lean`, `KdStorageApi.lean`; tied to the wrapper by its registry). Every Go `Storage` here is
a `*raft.MemoryStorage` or embeds one (`examples/raft/{antithesis,kvraft,kvfile,kvwitness,tracecheck}`; etcd's server
uses `raft.MemoryStorage`), and `MemoryStorage.Term`/`.Entries` are proved over the real code (`MemoryStorage__Term.lean`,
`__Entries.lean`). None is axiomatized or trusted. The law is not in today's contract or in `MemoryStorage.Term/Entries.spec`:
adding it is Spec text (items 1-2), proved, not assumed. (RaftWitness has its own copies; untouched.)

*Condition 2 (client adaptations, all mechanical):*
- `isRaftMsg`'s new conjunct: the three readers outside raft that destructure it positionally gain a `-`:
  `Proof/…/antithesis/AckedTerm.lean` (`isRaftMsg_xdst`), `Proof/…/antithesis/DrainB1Send.lean` (`isRaftMsg_shape_s`,
  `isRaftMsg_isMessage_s`, `sendFacts_of_x`). No client builds `isRaftMsg` (they build `stepIn` through `stepIn_intro`
  from `sentMsg`, which raft proves); the server and kvraft need nothing. Not in `Sim/`.
- The storage law: `kdStorage_isStorage` (KvRaft's own), `antStorage_isStorage` (Antithesis, not `Sim/`): each unfolds
  `isStorageP` and passes the new premise to `MemoryStorage.Term/Entries.spec` (`kdStorCompactedI` to `memCompacted` by the
  registry; Antithesis by `antStorCompactedNC_zero`). The server's goes through raft's `memStorage_isStorageT`.
- No client premise; no `TopLevel*`, `Api`/`Linked` law statement changes (the `isStorage` contract and `isRaftMsg`
  vocabulary change in meaning).

*Estimate.* Spec files edited: about 18 (items 1-5: ~15; (b): `isRaftMsg`, `RawNode.Step`, `raft.Step`), each with a
ledger entry. Proof files: about 60-80 (the raftLog read callers, `maybeSendAppend`/`Snapshot`, `stepLeader/Rest`, the
frame readers, `InvRaftPhys`, the `Ready`'s certificates, the receive path, the storage provers, RaftNoAx/KvRaft's own
files), plus the copies. Phases, each ending green:
1. withdraw (B), the storage law (items 1-2, the four provers): 1 session, 1 full build;
2. the raftLog posts (item 3) and `NGhost.cmp` with `"#Hcmp"`: 1 session, 1 full build;
3. the raise and its frames (items 4-5), F2 over `cmp` in `stepLeader`: 1.5-2 sessions, 2 full builds;
4. (b): the outbox clause, `isRaftMsg`, the receive path: 1-1.5 sessions, 1-2 full builds;
5. step 4 (elimination), gates, tcb, merge: 0.5 session, 1 full build.
**Total: about 5-6 helper sessions and 6-7 full VM builds** (not counting stage 3, the `Ready`'s H1/H2 and `cutWitV_cut`
application). Over the two-session budget: stopped here for the lead.

### T2 parked (2026-11-30, by the coordinator: usage budget)

**Branches.**
- `raft-tier2-t2/2026-11-30` @ `232eecd4b9`: gates green.
- `raft-tier2-t2-wip2/2026-11-30` @ `2ac6ae8d8d`: this design and estimate, and the green code `09ac56c05c` (full build green; gates not run).
- `raft-tier2-t2-wip/2026-11-30` @ `263c5a2505`: superseded by wip2, kept until T2 resumes.

**What is proved.**
- Stage 1a: the lag cut laws (`raft_cut_coreLag`, `raft_cutQLag`, `raft_crash_cutQLag`) against `cutWitM`, with `cutWitM_cutWit` (F1 at the cut).
- Stage 1b, the volatile witness:
  - `cutWitV`/`durWit` and their step laws;
  - `durWit` as `ownRaftGhost`'s last conjunct;
  - its D0 bound to the RawNode's `rs.dur` through `CrashNames.d` (agreed and set at the cut, handed back at a stop);
  - `witE`'s boot case;
  - `bootInit`'s strengthened precondition (text unchanged).
- Stage 2:
  - F1: a rejection carries `ackFrag (T, 0)`.
  - Step 1: the `ak` record, with the approved `raft.Step`/`stepLeader` spec edits plus `m.From' ≠ id`.
  - Step 2a: `HldOk`, the `stepfn ≠ stepLeader` window, `raft.reset`/`stepFollower` premises.
  - Step 2b (on wip2): F2 in `PrvalsOk`, the `switchToConfig`/`applyConfChange`/`loadState` premises. This is written against (B)'s `TermFromC` and `maybeSendSnapshot` premise, which (A) replaces.

**What is left.** F3 and the elimination, then stage 3 (the node-API laws `readyEnterAt_cutLag`/`_crashCutLag`, H1/H2 at the `Ready`), then T3.

The plan is (A) with route (b), as designed above. Its phases:

| phase | work | sessions | full builds |
|---|---|---|---|
| 1 | withdraw (B); the storage law | 1 | 1 |
| 2 | `raftLog` posts; `NGhost.cmp` with `#Hcmp` | 1 | 1 |
| 3 | raising `cmp`; frames; F2 in `stepLeader` | 1.5–2 | 2 |
| 4 | (b), F3 on `isRaftMsg` | 1–1.5 | 1–2 |
| 5 | step 4, gates, tcb, merge | 0.5 | 1 |
| | **total** | **5–6** | **6–7** |

Stage 3 and T3 come on top of that.

**Why (B) was withdrawn: the counterexample.**
1. Node n is durably at term 3. It holds leader 3's entry g at index x and has acknowledged `(3, i)` with i ≥ x.
2. Leader 6, elected without n, commits a term-2 entry f at x.
3. Leader 6 sends f to n. Under (B) that is allowed: f is at or below the commit, and n has no ack at term 6.
4. n writes f and crashes before writing the hard state.
5. The restart term stays 3, since the log's last term is 2. `durPers`' `hist` for `(3, i)` then has no admissible log at x.

Raft never sends f there without n's acknowledgement at term 6: after a failed snapshot to a compacted storage, it resends a snapshot. That is the knowledge (A)'s compaction mark adds.

**Landing step 2b alone: not recommended.**
- `09ac56c05c` carries (B)'s pieces: `TermFromC`, and `maybeSendSnapshot`'s `Next ≤ committed + 1` premise. Phase 1 reverts them, so landing them would push spec churn onto lean.
- It has no gates run.
- Its ghost machinery (the `ak` record, F2) has no user until F3 and stage 3 exist.
- `232eecd4b9` is gated, but it too only adds machinery without a consumer.
- Both stay on their branches until T2 resumes.

### T2 resumed (2026-12-01, zeldovich-proving-3, track t2): (A) refined to per-peer floors, the full table first

Branch `raft-tier2-t2-wip2/2026-11-30`, merged with `lean` @ `48681d34f5` (`d75fbd423a`, full build green).

**Phase 1 (built): the storage law.** `isStorageP`'s `HTerm`/`HEntries` take `storCompacted st c` (any `c`) and a
success reads at or above it (`c ≤ i0`, `c < lo`); the same at `MemoryStorage.Term/Entries.spec` (`memCompacted γs c`,
proved from the lock's compaction point), Antithesis' `bootStorage.Term/Entries.spec` (wrappers, mirrored), kvraft's
`Storage.wp_Term/_Entries` (lemmas), and the view `isStorageWith` (`n`, `⌜n ≤ 0⌝ ∨ CT n`). Provers: `memStorage_isStorageP`,
`antStorage_isStorage` (`c = 0` by `antStorCompactedNC_zero`), `kdStorage_isStorage`; the trace check's harness goes
through `memStorage_isStorageP`. Clients passing `c = 0`: the server's `replayTermsFromStorage`, Antithesis' `node__start`.
Ledger: the 2026-12-01 storage-law entry.

**The refinement (why not `NGhost.cmp`).** Raising a node-wide `NGhost.cmp` in `maybeSendAppend` changes the post state of
`maybeSendAppend`, `maybeSendSnapshot`, `sendAppend`, `bcastAppend` and every frame above them (`stepLeader`'s results,
`stepCandidate`, `switchToConfig`/`applyConfChange`, `raft.Step`'s `NetFrameAk`/`AkStep`, `advFrame`), about fifteen Spec
files and their readers. The knowledge `cmp` carries is per peer and only needs to be *known*, not named by the state:
so F2 moves out of `PrvalsOk` (back to the bounds) into a persistent conjunct of `ownRaftPhys`, each peer with its own
storage-backed floor:

    prAkV s v p := ⌜(s.gh.ak !! (v, s.term)).isSome⌝ ∨ ∃ c, storPast s.logst.storage c ∗ ⌜PrAkC c s v p⌝
    PrAkC c s v p := TF (max Next F) ∧ (snapshot → TF F) ∧ (replicate → TF (max (Match+1) F))
      where F := min (max c prev.index) (logOff s.logst),  TF x := TermFromL s.logst s.term x
    prAkW s := □ ∀ v p, ⌜s.prvals !! v = some p ∧ s.role = .leader ∧ s.stepfn = stepFuncOf .leader ∧ v ≠ s.lead⌝ → prAkV s v p
    logOff ls := if ls.snap.isSome then prev.index else prev.index + |sents| + 1   (where the log answers itself)

No `NState`/`NGhost` field, no post or frame changes. Spec text: `switchToConfig`'s `"Hback"` takes `prAkW` of the new state
and the 2b pure premise becomes a precondition `prAkW { s with prvals := pvs }`; `maybeSendSnapshot`'s (B) premise becomes
`⌜Next ≤ prev.index⌝ ∨ storPast storage Next` (with `Next ≤ logOff`); `raftLog.term/snapshot/entries/slice` gain the
storage-law posts (below). (B)'s `TermFromC` goes.

**The table: every transition of a tracked peer `v ≠ id` of a leader stepping as one, unrecorded (recorded peers are F2's
left disjunct and stay recorded: `ak` only grows).**

| transition | `Next` / state after | floor `c` | why `PrAkC` holds after |
|---|---|---|---|
| `reset` (`becomeLeader`) | `last+1`, probe | `0` | `TF (last+1)` vacuous (`TermFromL.past`) |
| `initProgress` (confchange, new peer) | `max(last,1)`, probe | `0` | `LastTermOk` (premise of `applyConfChange`): `TF last` |
| confchange, kept peer (`PrKept`) | unchanged | old | the same `PrAkC` (fields kept) |
| `SentEntries` | `Next` grows | same | `TF` monotone in `x` |
| `MaybeUpdate`/`MaybeDecrTo` at a non-zero accept / reject | any | - | recorded (`stepLeader`'s premise, step 1) |
| accept at index `0`, probe shortcut `BecomeReplicate` | `Match+1 = Next` | same | replicate clause = `TF (max Next F)` |
| `BecomeProbe` from replicate | `Match+1` | same | replicate clause |
| `BecomeProbe` from snapshot (`MsgSnapStatus` accept or reject, `MsgUnreachable`?) | `max(Match,Pending)+1` or `Match+1` | same | snapshot clause `TF F` ⇒ `TF (max Next F)` |
| `BecomeSnapshot(i)` after (F-a) `term(Next-1)` failed below `prev` | `i+1`, snapshot | same | `Next ≤ prev ≤ F`: `TF F = TF (max Next F)` |
| `BecomeSnapshot(i)` after (F-b) `term(Next-1)` failed in range (storage) | `i+1`, snapshot | `max c Next` | `storPast Next` (term's D19i post), `Next ≤ logOff` (new post: in-range errors are below `logOff`); `F' ≥ max Next F` |
| `BecomeSnapshot(i)` after (F-c) `entries(Next)` `ErrCompacted` | `i+1`, snapshot | `max c Next` | `storPast Next`, `Next < logOff` (new post of `entries`/`slice`) |
| log change at the leader (append, `stableTo`, `stableSnapTo`, commit, `appliedTo`) | unchanged | same | `TermsKept` (terms kept or `T`), `prev` and `logOff` not lower, so `F` not lower |
| `ak` grows, term/role/`lead`/`stepfn` stores | - | - | as 2b (vacuous outside the guards, `HldOk`) |

**The sends (F3), where `PrAkC` is used.**

| send | why the entries / snapshot are of the term `T` |
|---|---|
| `maybeSendAppend`, `term(Next-1)` and `entries(Next)` succeed | `raftLog.term` with `k := c` (`storPast c`): `c ≤ Next-1` (storage read) or `logOff ≤ Next-1` (the log's own part); with `prev ≤ Next-1`, `F ≤ Next`, so `TF Next`: every entry sent (`es <+: plogFrom … Next`) is of `T` |
| `maybeSendSnapshot` after (F-a/b/c) | snapshot index `i`: `raftLog.snapshot` with `k := c'`: `c' ≤ i` (storage, with `prev ≤ i`) or `logOff ≤ i` (pending); so `F' ≤ i`, `TF F'`, and `i` is in the log (`plogTermAt … i = some sv.Term`): `sv.Term = T` |

**The reads' new posts (phase 2; built with phase 1, ledger entry below).** `raftLog.term(i)` given `storPast k`: `err = nil →
k ≤ i ∨ logOff ≤ i` (unstable entries and the pending snapshot are at or above `logOff`, a storage read is above `k` by the
storage law). `raftLog.snapshot` given `storPast k`: the snapshot at or past `k` or `logOff`. Still to add: `raftLog.term`'s
in-range error below `logOff`, and `entries`/`slice`'s `ErrCompacted` with `lo < logOff`.

**Refinement, as built (2026-12-01, later the same session).** `logOff` is gone: the floor is
`cutFloor c ls := if ls.snap.isSome then base else max c base` (a pending snapshot is the log's own base; with none, the
peer's storage-backed `c`). `TermsKept` carries the base not lower, no snapshot newly pending, and the storage. The fallbacks:
(F-a) below the base, floor `0`; (F-b) `term`'s storage `ErrCompacted` in range, no snapshot pending (`term`'s new post),
floor `Next`; (F-c) `entries`' `ErrCompacted`, no snapshot pending (`slice`'s new post), floor `Next`. `raftLog.term` keeps
its old precondition (no `k`). **Phase 4 needs** the success law at the send: `entries(Next)` succeeds only at or above
`firstIndex`, which is above every `storPast k` (no snapshot pending): `raftLog.firstIndex`'s post `ls.snap = none → k < i`
given `storPast k` (the view's `HFirstIndex` with `n`), passed through `mustCheckOutOfBounds`/`slice`/`entries`. Not built yet.

**Status (2026-12-01, end of the t2 session's first run).** Phases 1-3 built as (P) at `0ab2709097`: full build green
(32,574 jobs) and `etc/gates.sh` all passed on the VM; no axiom, `sorry`, `TopLevel*`, `Api`/`Linked` or client-premise
change. Phase 4a (the success law of `entries`, above) given to a helper (`raft-tier2-t2-4a/2026-12-01`).

**Phase 4b, the plan (exact).**
1. *F3 at the sends.* `maybeSendAppend` takes the peer's `prAkV` through `ownRaftPhysC_pr_updV` (its floor `c` with
   `storPast c`) before `entries(Next)`, calls `entries` at `k := c`: success with no snapshot pending gives `c < Next`, so
   `cutFloor c ≤ Next` (with one pending, `cutFloor = base < Next`); `PrAkC.termFrom` gives `TermFromL … Next`; every entry
   sent (`es <+: plogFrom base log Next`) is of the term (a `plogFrom` lemma: a prefix's entries are at indices `≥ Next`
   with their terms). Recorded peers: `(s.gh.ak !! (to, s.term)).isSome`. `maybeSendSnapshot`: `raftLog.snapshot` at
   `k := c'` (the raised floor) gives `c' ≤ index ∨ pending`, with `base ≤ index` (`plogTermAt … = some`), so
   `cutFloor c' ≤ index` and the snapshot clause gives `sv.Term = s.term`.
2. *The outbox clause* (the `xt` precedent, `140481caa2`): `raft.send`'s `SendOk` gains, for an `.app`/`.snap`, `(entries
   of m.term) ∨ (s.gh.ak !! (m.dst, m.term)).isSome` (resp. `logterm = term`); `XQOk` (or a sibling of `XfOk`) keeps it for
   the queued messages, stable as `ak` grows; every other message type vacuous.
3. *The `Ready`*: `RawNode__ReadyAbs` turns the clause into `□ msgF3 γ (abs m)` with `akW` (`xfW`'s third part: each
   recorded pair has an entered acknowledgement, `ackFrag`), as `ownRawNodeReadyS_xcerts` does for `xt`.
4. *`isRaftMsg`* (`ApiVocab.lean`, and RaftNoAx's own): a last conjunct `□ msgF3 γ (abs)` (approved). Readers: Antithesis
   `AckedTerm.lean`, `DrainB1Send.lean` (a `-` in four patterns). Receive: `stepIn_intro_impl` passes it; `RawNode.Step.spec`
   and `raft.Step.spec` gain `"#Hf3"`; the dispatchers pass it to `ownRaftGhost_step_app_accept`/`_snap_restore`.
5. *Step 4*: drop `MsgCarries`, `witE`'s fourth case and `cutWitV_cut`'s `□ ∀ m, isMessage γ m -∗ msgF3 γ m`.
Then stage 3 (the node-API cut laws `readyEnterAt_cutLag`/`_crashCutLag`, H1/H2 at the `Ready`) and T3.

### Phase 4b items 1-2 (2026-12-01, helper 4b): F3 at the sends, and on the outbox

**Today.** `raft.send.spec`'s `SendOk` says nothing of a `MsgApp`'s entries' terms nor of a `MsgSnap`'s term; the outbox
invariant `XQOk` keeps only the transfer messages' facts. `maybeSendAppend` (and `sendAppend`, `bcastAppend`, `stepLeader`)
know `s.role = .leader` only.

**With this change.**

    SendOk (b) … ∧ (m.Type' = MsgApp → (∀ e ∈ ents, e.Term' = s.term) ∨ (s.gh.ak !! (m.To', s.term)).isSome) ∧ out = …
    SnapOut … := m.Type' = MsgSnap → ∃ sv, sn = some sv ∧ out = … ∧
      (sv.Metadata'.Term' = s.term ∨ (s.gh.ak !! (m.To', s.term)).isSome)
    XQOk id s st := … ∧ MsgF3Q s st      -- the same of a queued message, at its own term (`InvRaftPhys.lean`)

`maybeSendAppend` reads the peer's floor `cf` (`ownRaftPhysC_f2`, `prAkW_lookup`) and calls `entries(Next)` at `k := cf`:
success puts `cutFloor cf ≤ Next` (no snapshot pending: `cf < Next`; pending: the base), `PrAkC.termFrom` gives
`TermFromL … Next`, and `TermFromL.prefix_terms` (`Defs.lean`) every entry sent of the term. `maybeSendSnapshot` calls
`raftLog.snapshot` at `k := max cf n` (the floor raised, as `BecomeSnapshot` keeps it): the index is at or past
`cutFloor (max cf n)`, from which the log's terms are the node's (`Next ≤ cutFloor n`). Both read F2 under its guard, so
`maybeSendAppend`, `sendAppend`, `bcastAppend`, `stepLeader` take `s.stepfn = stepFuncOf .leader`, `maybeSendSnapshot` the
role and the step function, `switchToConfig` and `applyConfChange` (all three statements) `s.role = .leader → s.stepfn =
stepFuncOf .leader`.

**Why.** Item 1-2 of the phase 4b plan: the receiver's `msgF3` (items 3-4) is read off the queued messages at the `Ready`.

**Risk.** Raft-internal premises only: callers have them from `NStateWf` (`raft.Step`'s dispatchers, `RawNode.ApplyConfChange`,
`wp_applyConf_dyn`, `node.run`), `becomeLeader`'s state (`stepCandidate`) or a follower's role (`Bootstrap`, `appliedSnap`).
No `Api`/`Linked`/`isRaftMsg` text, no client premise, no `NState` field, no frame change. Two ledger entries (2026-12-01,
phase 4b).

### Phase 4b items 3-5 (2026-12-01, helper 4c): F3 at the `Ready`, on `isRaftMsg`, at the receive; the elimination

**Today.** A `Ready` hands out a message's `isMessage` and certificates, not F3; the receiver's `raft.Step` takes nothing of
it, and the volatile witness of an accepted `MsgApp` or restored `MsgSnap` is the message itself (`witE`'s interim case,
`MsgCarries`), which `cutWitV_cut` discharges only under `□ (∀ m, isMessage γ m -∗ msgF3 γ m)`.

**With this change.**

    isRaftMsg γ id st := … ∗ □ (∀ a, ⌜msgAbs st (some a)⌝ -∗ msgF3 γ a)          -- last conjunct
    msgF3 γ m (.snap) := ⌜uint.Z m.term ≤ uint.Z m.logterm⌝ ∨ ∃ i, ackFrag γ m.dst m.term i   -- was `=`
    raft.Step.spec, RawNode.Step.spec, RawNode.Step.form (apiSpec), netP:
      "#Hf3" ∷ □ (∀ a, ⌜msgAbs ⟨m, ents, sn, ctx, rs⟩ (some a)⌝ -∗ msgF3 γ a)
    recvMsg γ m := isMessage γ m ∗ msgF3 γ m      -- what the refinement takes of each consumed message
    witE: (⌜L' = D0.term ∨ L' ≤ f.term⌝ ∨ ∃ i, ackFrag γ id L' i)                  -- no message case
    cutWitV_cut: no F3 hypothesis

The `Ready` reads `MsgF3Q` (the outbox clause) and `xfW`'s `akW` (`msgF3_of_q`); `stepIn_intro` passes `isRaftMsg`'s F3 into
`netP`; the node loop, the traced receive and `RawNode.Step(Abs)` pass it to `raft.Step`, whose dispatchers hand it, through
`ghost_step_md`/`ghost_stepCD(S)` and `ownRaftGhost_stepC`/`ownRaftGhostR_stepR` (lists of `recvMsg`), to
`ownRaftGhost_step_app_accept`/`_snap_restore`; `durWit_accept`/`_restore` then give `witE`'s term or acknowledgement case.
Local messages discharge `"#Hf3"` by `msgF3s_of_ne`. The server's snapshot replacement keeps F3 because the new snapshot's
term is at least the old one's (`isMessage_snap_recontent`'s new post, by `recs_mono`), hence the `≤`.

**Why.** Items 3-5 of the phase 4b plan: the lag cut's witness (`cutWitM`) from the volatile clause alone.

**Risk.** Client-visible, approved (coordinator-E, option (1)): `RawNode.Step.apiSpec`'s new premise, which the Antithesis
harness fills from `isRaftMsg` (`netMsg`/`sendFacts` gain `□ msgF3 γ m`; `sendFacts_of`, the clone laws and `node__step`;
the two `isRaftMsg` patterns gain a `-`); nothing in `Sim/`, no `TopLevel*`, no axiom or `sorry`. `msgF3`'s snapshot clause
is weaker (`≤`), enough for `witE` (`L' ≤ f.term`). Two ledger entries (2026-12-01, phase 4b items 3-5).

### T2 stage 3 (2026-12-01, helper s3): the node-API lag cut laws

Branch `raft-tier2-s3/2026-12-01` (off `ce250e35e1`). Ledger: the five 2026-12-01 "T2 stage 3" entries. No axiom,
`sorry`, trusted code, `TopLevel*`, client file or existing law statement changed.

**`NodeDriverState.CutOkLag` (`NodeApiVocab.lean`, new).** *Today:* a `Ready` that changes the term or the vote has no
cut point. *With:* `wp.tv = false ∧ ¬ (term and vote kept) ∧ ∃ es L, st'.handling = some (es, L) ∧ wp.snap = L.isSome ∧
(L.isSome ∨ 0 < wp.k) ∧ CutOk st.durable (L.map (·.snap)) es wp.k` (stage 1a's planned text). *Why:* #66's order
(snapshot and entries before the hard state) for every `Ready`. *Risk:* none; new vocabulary.

**`NodeDriverState.cutStateL` (`NodeApiVocab.lean`, new; `cutState` unchanged).** *Today:* `cutState` gives the cut with
the old term and vote at every `tv = false` point. *With:* `cutStateL` is `RaftState.cutLag` at a point that writes neither
term nor vote of a `Ready` that changes one and writes something of the batch, else `cutState`; laws `cutStateL_init`,
`cutStateL_cutOkAt`, `cutStateL_lag`. *Why:* the plan put the lag state in `cutState` itself, but kvraft's `SplitPlan`
proves `cutState_none`/`cutState_some` by `rfl` at `tv = false` points, which a case split on the term breaks, and this
stage may not edit kvraft. T3 can fold `cutStateL` into `cutState` once those two lemmas take the `CutOkAt` premise.
*Risk:* none; new vocabulary. (`RaftState.lagOf`/`cutLag` moved from `Protocol/EnterCutLag.lean` to
`Protocol/RaftState.lean`, names unchanged, so the vocabulary does not import the protocol's cut laws.)

**`readyEnterAt_cutLag` / `readyEnterAt_crashCutLag` (`InvNode.lean`, new).** *Today:* `readyEnterAt_cut`/`_crashCut`
at `CutOkAt` points only. *With:* the same at a `CutOkLag` point `wp'`, the states `cutStateL`, and the premise
`γ.bootLen = 0`. *Why:* T3 (kvraft writes every `Ready` as separate durable writes). *Risk:* the `bootLen` premise
(deviation from the plan): a booted node's first `Ready` carries the bootstrap entries, whose only volatile witness is
`witE`'s boot case; `cutWitM` and T1's `cutWit`/`durPers_cutLag_core` have no boot case, so `cutWitV_cut`'s H0 is
discharged from `γ.reBoot = []` (the batch's first entry is above the base, so not position `0`). kvraft allocates with
`bootLen = 0` (`cluster_alloc_nb`). Lifting it: a boot case in `cutWit`/`cutWitM` and in `durPers_cutLag_core` (okL's
third case, `X = γ.reBoot`, at `x ≤ |reBoot|`: `hist_wit` and `cut_ack_wit` each need a variant).

**`readyEnterAt_fromL` (`InvNode.lean`, new).** *Today:* `readyEnterAt_from` enters from `cutState`. *With:*
`readyEnterAt … wp ⊢ readyEnter … { st with durable := st.cutStateL st' wp } st' ms`. *Why:* after a lag cut the client
enters the batch from the lag state (the write that completes the batch: `readyEnter`'s live and crash laws). *Risk:* none.

**Internal (for review).**
- `lagWit γ id D snap es` (`Protocol/GhostState.lean`, after `durWit`): `∃ b l, cutWitV γ id D b l ∗ ⌜H1 ∧ H2⌝`.
  `ownRawNodeReady_handout(_at)` (`InvRawnodeReady.lean`) gains it as a last output, from the clause `ownRaftGhost_cut`
  hands out (H1: `Hpvl`, the loan's snapshot is `prev`; H2: the batch is `nextUnstable`, a suffix of the unstable
  entries); `RawNode__ReadyAbs` and `TracedRawNodeReady` drop it. `readyCut` (`InvNodeChan.lean`) gains it against the
  recorded durable state (`node__run_gated` passes it); `readyEnterAtI` (`InvApi.lean`) gains it against `st.durable`
  (`readyEnterAtI_intro`'s new last premise, from `readyCut` at the receive), and its point disjunct reads
  `⌜CutOkAt ∨ CutOkLag⌝ ∗ durPers …` (existing laws: `Hcw.elim (·.1) (·.1)`).
- `lagWit_cutWitM` (`Protocol/CutWitV.lean`): `γ.reBoot = [] → CutOk … k → (snap.isSome ∨ 0 < k) → lagWit ⊢ cutWitM`.
- `durPers_prefix_lastTerm`, `durPers_cutLag_term` (`Protocol/EnterCutLag.lean`): the lag cut's term is at most the
  batch's; `raft_cut_coreLag`, `raft_cutQLag`, `raft_crash_cutQLag` (no other caller) return it, for `raftState`'s
  `termLB` at the lag state.

**Not done.** No crash law at a `CrashOkTV` point *after* a lag point (the T3 order writes the hard state last, entering
the batch); the `CutOk` conflict condition is unchanged (the witness at the cut needs the first entry new to the durable
state, which `CutOk` states). (No `interface/` to regenerate: removed in `761f147a76`.) Full build green on the VM (32,585 jobs); `api-check`, `tier-check`, `gen-raft-tla --check`, `copy-part --check` pass.

### T3 (2026-12-01, zeldovich-proving-3, track t3): the interleaving table, before any fix

Branch `kvraft-noatomic-t3/2026-12-01` (off stage 3, `fcfb4e9a64`). T3's goal (the T-plan's row, and coordinator-E at A:
"the end state has no such check in the driver"): kvraft's driver writes every `Ready` as separate durable writes
(`splitAllowed` removed) and keeps no Go `CutOk` check (`snapSplit`, `entsSplit`).

**The writes** (`split.go`, after T3): (1) the snapshot alone, (2) entry chunks `1 ≤ c < len`, (3) all the entries with
the hard state before the `Ready`, (4) the full image (the new hard state). Kinds of `Ready`: **K** keeps the term and
the vote; **V** changes the vote at the same term; **T** changes the term. Write point after each: (1) `(true,0,false)`,
(2) `(s,c,false)`, (3) `(s,len,false)`, (4) entered.

| # | Ready | write | `CutOk` | the law today (stage 3) | after T3 |
|---|---|---|---|---|---|
| 1 | K | 1, 2 | holds | `readyEnterAt_cut`/`_crashCut` (`CutOkAt`) | same |
| 2 | K | 3 | (not needed) | `readyEnterAt_live` (the commit lags, #64) | same |
| 3 | K | 4 | — | no move (entered at 3), or `_live` if 3 skipped | same |
| 4 | V, T | 1, 2 | holds | `readyEnterAt_cutLag`/`_crashCutLag` (`CutOkLag`, `cutStateL`), `bootLen = 0` | same, `cutState` (folded) |
| 5 | V, T | 3 (`k = len`) | holds | **none**: `CutOk` has `k = 0 ∨ k < len` | `CutOkLag` at `k ≤ len` (gap G1) |
| 6 | V, T | 4 | — | `readyEnterAt_fromL`, then `readyEnter`'s live law | same |
| 7 | any | crash after 1–3 | — | `_crashCut`/`_crashCutLag`; restart over `StorageHolds`' lag disjunct | kvraft's file invariant must allow the lag disjunct (gap G2) |
| 8 | K | 1–2 | **fails** | written whole (Go check) | gap G3 |
| 9 | V, T | 1–3 | **fails** | written whole (Go check) | gap G3 |

**G1** (raft, small): `CutOk`'s `k = 0 ∨ k < len` is for the term-keeping cut (the full point is the enter); a lag
cut at `k = len` is the batch's log with the old hard state. `durPers_cutLag_core` already takes any prefix `esH` of
the batch's log containing the conflict, so only `durPers_cutLag`'s case split (`hklt`) and `CutOkLag`'s range change.

**G2** (kvraft, medium): kvraft's invariants hold `StorageHoldsTV S (kdContents I)` of every image. A lag point's
state (`cutLag`: term raised to the cut log's last term, no vote) has the image's old hard state below it, which is
`StorageHolds`' lag disjunct, not `StorageHoldsTV`. Lag states arise only inside the `dmu` hold of a V/T `Ready`
(writes 1–3) and at a restart after a crash there; the snapshotter (which needs `StorageHoldsTV`) runs only at
`dmu` idle. So: the window's file record takes `StorageHolds`, the idle phase keeps `StorageHoldsTV`.
(Helper k, 2026-12-01: not quite. After a crash at a lag point the restart's hard state is raised (`σ.rhsAt S`), but
`openStorage` built the image from the file's lower term, and no later `Ready` writes the raised term (raft's
`prevHardSt` is the raised one), so the idle image stayed below the driver's state for many `Ready`s. Fixed in Go:
`openStorage` raises a stored term below the log's last entry's to it, with no vote, as `newRaft`'s step 1 does; the
image then holds the restart state in `StorageHoldsTV`, and only the file record weakens to `StorageHolds`.)

**G3** (raft, large, not in the T-plan): **raft's `Ready` can fail `CutOk`**, so dropping the Go check needs new raft
reasoning, not only a premise on the laws. The interleaving (v3.7, `log.go` `maybeAppend`, `log_unstable.go`
`truncateAndAppend`):

| step | node N | volatile log at `o` | `unstable.offset` | durable (`D0`) at `o` |
|---|---|---|---|---|
| 0 | holds `(o, t_s)` durably, acked at terms `< t_u` | `t_s` | `> o` | `t_s` |
| 1 | accepts leader `t_u`'s `MsgApp`, conflict at `o` | `t_u` | `o` | `t_s` |
| 2 | (no `Ready` taken) accepts leader `t_n > t_u`'s `MsgApp` with `(o, t_s), …` (its log has `t_s` at `o`; `t_u`'s entry was never committed) | `t_s` (conflict with `t_u` at `o`: `fromIndex ≤ offset`, replaced) | `o` | `t_s` |
| 3 | the `Ready` (a T `Ready`: term `t_n`) | — | — | its first entry `(o, t_s)` **is held by `D0`** |

A cut at `k ≤ j` (`j` the matching prefix) truncates `D0`'s log above `o + k - 1` with no divergence in the cut log:
`durPers`' `hist` for an acknowledgement `(t, i ≥ o + k)` then needs two `okL` logs diverging at or below its position,
and the only such pair is `t_u`'s log against `D0`'s at `o`, which the volatile state forgot at step 2 (`cutWitV`
witnesses only entries new to `D0`). The snapshot analogue: step 2 a `MsgSnap` at `(idx ≥ o, t)` that `D0` holds,
restored because the volatile log (with `t_u` at `o`) does not match it. Raft is safe there (the dropped positions
were never committed: `t_u`'s leader has another entry at `o`), but the proof needs that fact remembered.

**The fix, on paper** (proof-internal; T3b):
- `durWit` gains a persistent **drop witness**: `dropW γ id D0 p := ∃ f, ⌜f.index' ≤ p ∧ DNew D0 f⌝ ∗ witE γ id D0 f false`
  (some position at or below `p` was overwritten since the cut, by an entry with a witness); the overwrite steps
  (`durWit_accept`, `_restore`) mint it from `cutWitV`'s clause B of the new entry; the cut resets it with `D0`.
- The RawNode's handout gains: the batch's first position `o` (the snapshot's index for a snapshot) is at most
  `D0.last + 1` and above `D0.base`, and `D0` holds its entry → `dropW D0 o` (from the unstable's history: an
  `unstable.offset ≤ D0.last` arises only by a truncation, whose new entry is new to `D0`).
- A new core lemma `durPers_cutTrunc` (`EnterCutLag`): the cut log a prefix of `D0`'s (or `D0`'s up to the matching
  prefix, then the batch's), the divergence at `q ≤` every dropped position from `dropW` and `D0`'s own `hist` at `q`.
- `CutOk`'s "not held" clauses go; its bounds come from the hand-out; `CutOkAt`/`CutOkLag` become `k`-range only, so
  kvraft discharges them with no Go check.
Estimate: 3–5 h, 3–4 full builds (the `GhostState` cone; `durWit` is in `ownRaftGhost`).

**Order.** T3a (rows 4–7: G1, G2, `splitAllowed` removed, the fold; the Go `CutOk` check kept, as at A) then T3b
(rows 8–9: G3, the Go check removed).

**T3b, where the drop witness lives (refined, 2026-12-01).** Let `u` be `ls.inprogress` (the first index of
`nextUnstable`, where the next `Ready`'s batch starts) and `D` the `RawNode`'s `rs.dur` (the durable state the next
batch is cut from, every handed-out batch applied: so the volatile log agrees with `D` below `u`, `LogPersistRel`,
`HDt`). The invariant is the `RawNode`'s, not `PState`'s (which stays untouched): `rawDrop γ id rs ls :=
⌜uint.nat u ≤ D.last⌝ -∗ dropW γ id D u`, persistent. Its maintenance, step by step:

| step | `u` | why `rawDrop` holds after |
|---|---|---|
| `acceptReady` (hand-out) | the log's end + 1 | `D' = readyDurable …` ends at the batch's last index: `u' = D'.last + 1`, vacuous |
| append at the end | unchanged | `D`, `u` unchanged |
| `truncateAndAppend` at `t ≥ u` | unchanged | as before |
| `truncateAndAppend` at `t < u` | `t` | `findConflict`: the new entry at `t` differs from the log's, which is `D`'s below `u`: new to `D`, in the new volatile log, so `cutWitV`'s clause B gives its `witE`: `dropW D t` |
| `restore` (snapshot `(i, T)`) | `i + 1` | restored only if the volatile log does not hold `(i, T)`; if `D` holds it, the log differs from `D` at `i`, so `i ≥ u` and the old `dropW D u` serves (`u ≤ i`); the batch's snapshot case reads `dropW D u'` with `u' ≤ i` |
| `stableTo`/`Advance`, the cut | — | `D` moves to the batch's durable state and `u` is past it: vacuous; `dropW` against the old `D` is dropped |
| crash, restart | — | fresh `RawNode`: `u = D.last + 1` |

The truncation row needs `raft.Step`'s post (through `RawNode.Step`) to hand the new log's `cutWitV` out (it is
persistent, in `durWit`), and the conflict index's facts (`findConflict`'s post, `raftLog.maybeAppend`). The hand-out then
gives, with `lagWit`: the batch's bounds (`ReadyFacts`: `e0.Index ≤ D.last + 1`, above the durable commit, so above
`D.base`; a snapshot's index above it) and `rawDrop`. The cut laws (`durPers_cutLag_core` and `durPers_cut`) get a
second witness form: the cut log is `D`'s up to the batch's first new position or below, and `dropW D u` gives an `okL`
pair diverging at or below every dropped position (`hist_drop`: `D`'s own `hist` at the drop position against the
witness's log).

**T3b core, helper c (2026-12-01, `kvraft-noatomic-t3-c/2026-12-01` @ `e027578754`, `Protocol/EnterCutDrop.lean`).** `dropW γ
D0 p T` (an entry `f` new to `D0` at or below `p`, in a leader's full log of a term `L'` with `D0.term ≤ L' ≤ T`, or the
bootstrap log's), `DropOk` (`CutOkLe`'s bounds, no "not held" clause), and two laws: `durPers_cutDrop` (term-keeping cut,
`T = S0.term`) and `durPers_cutLagDrop` (lag cut, `T` = the lag state's term, plus a snapshot certificate at a term not
above it). **The lag law does not cover G3's own interleaving**: there the lag state's term is `t_s` (the truncated log's
last term), the only witness is `t_u > t_s`, and `hist` of an acknowledgement `(t_s, i > o)` needs two diverging logs of
leaders in `[t_s, t_s + 1)`: false in that state, though raft is safe there (`t_u`'s election shows the entries were
never committed; etcd's WAL can reach the state). Options (a)–(d) posted on #66 (7303515491).

### T3a kvraft proof (2026-12-01, helper k): every `Ready` split, the lag points, G2 at the restart

Branch `kvraft-noatomic-t3-k/2026-12-01`. `kvraft_robust`/`kvraft_udp_robust` and their `TopLevelDefs` unchanged; no axiom,
`sorry` or trusted code.

**G2 was wider than the table said.** A crash at a lag point leaves a file whose hard state is below the durable state
(`cutLag`: the term raised, no vote). `RestartNode` takes that (`StorageHolds`' lag disjunct), but `openStorage` kept
the file's hard state in the image and `run`'s `hs`, while raft's `prevHardSt` is the raised one, so no `Ready` writes
the raised term: the idle `dmu` invariant (`StorageHoldsTV` of the image, `KdImgC`'s same term) failed after such a
restart, for an unbounded time. Fix (Go, lead's `f2fad2dfbe`): `openStorage` raises a stored term below the log's last
entry's, no vote, as `newRaft`'s step 1 does (`imgRaise`). The image and the `MemoryStorage` then hold the hard state
raft restarts at; only the file record (`fileHolds`) takes `StorageHolds`.

**Raft addition (main tree, `Proof/go_etcd_io/raft/v3/DurableLastFits.lean`; copies by `etc/copy-part.py`):**
`raftState_lastTerm : raftState γ id S ⊢ raftState γ id S ∗ ⌜uint.Z (plogLast S.base S.ents).term' ≤ uint.Z S.term⌝`
(from `durPers_lastTerm`). `kv_restartAu` uses it at the durable state in the file invariant: a file holding `S` in the
term-and-vote disjunct is not raised (`holds_raise`).

**kvraft (internal).**
- `SplitDefs`: `write3B M so ch es = ch && (snapSplitB M so || (so.isNone && entsSplit))`; `ReadyImgs` has no `split`.
- `SplitPlan`: `KdStepOk`'s cut takes `CutOkAt ∨ CutOkLag`; `PlanFrom` holds `StorageHolds`; `cut_holds` (a cut image is
  a `CutOkAt` point holding `cutAt`, or a `CutOkLag` point holding `cutLag` by `holds_lagOf`, the lag disjunct); write 3
  of a V/T `Ready` is a lag cut at `k = len` (`plan_tail_cut`), write 4 its enter; `cutState_none`/`_some` take the
  "keeps term and vote" premise; `cutOk_ents`/`cutOk_snap` give `CutOkLe`.
- `kdMoveOk γc`: a cut is `CutOkAt ∨ (γc.bootLen = 0 ∧ CutOkLag)`; `isReplica` carries `bootLen = 0` (`newReplica`'s
  premise, `start`'s `kvStartGlobals`); `kd_writeAU`/`BootLemmas` apply `readyEnterAt_cutLag`/`_crashCutLag`.
- `fileHolds`, `holds_commit_only`, `kd_enter_now`: `StorageHolds`; the idle phase keeps `StorageHoldsTV`.
- Specs: `Storage.saveReady` (no `split`), `openStorage` (the raised image), `newReplica` (`M = imgRaise f`,
  `bootLen = 0`); `splitAllowed` deleted. Links regenerated.

### T3 (2026-12-01, lead): F3 bounds the drop witness by `D.term`; route R not needed for T3

Helper g's Go test (`g3_test.go`): with raft's own messages G3 never occurs (1000 seeds, 564,797 `Ready`s); it occurs only
when the restoring message is delivered before the leader could send it. The reason is F3 (`msgF3`, T2): a restoring
message `M` (term ≥ the node's term ≥ the overwrite witness's leader `L'`) carries an entry or snapshot `D` holds, so
either all its entries are of `M.term` (then `M.term = e0.term ≤ D.term`), the snapshot's term is at least `M.term`
(`≤ D.term`, since `D` holds it), or the node has an entered acknowledgement of `M.term` (`≤ D.term`). So `L' ≤ D.term ≤`
the lag state's term, and helper c's laws (`durPers_cutDrop`, `durPers_cutLagDrop`, `snapCert` from `M`'s sender at
`M.term`) cover G3, G4 and G5 with `hist`, `okL`, `ackOk` and `lc_core` unchanged. Helper d's counterexample assumes the
restoring message carries no fact. Route R (prototype `kvraft-noatomic-t3-p/2026-12-01` @ `6d6f497f29`, GO for R1–R6,
R7 NO-GO) is paused, kept for the server's torn-`Save` tier if ever needed. (Helper f, paused before editing: `winOrd`
inside `isWin` does not typecheck as the prototype placed it (`cq` is defined above `isWin`): `certR` would move into
`voteJust`.) Posted on #66 (7306468852).

### T3b, helper r (2026-12-01): the `RawNode`'s drop witness and the cut laws without the log check

Branch `kvraft-noatomic-t3-r/2026-12-01`. Ledger: the two 2026-12-01 "helper r" entries. No axiom, `sorry`, trusted code,
`TopLevel*`, `raft.Step`/`RawNode.Step` spec or kvraft file changed. Term-changing `Ready`s keep their laws (D/R).

**`CutOkAt` (`NodeApiVocab.lean`).** *Today:* `… ∧ CutOk st.durable (L.map (·.snap)) es wp.k` (range, bounds, first
entry or snapshot not in the stored log). *With:* `… ∧ (wp.k = 0 ∨ wp.k < es.length)`. *Why:* G3 (a `Ready` whose first
entry the durable state holds) and no Go log check in the driver. *Risk:* none for clients (weaker premise, names kept);
the bounds come from the hand-out, a held first entry from the drop witness (below).

**`CutOkLag` (`NodeApiVocab.lean`).** *Today:* `… ∧ CutOkLe st.durable (L.map (·.snap)) es wp.k`. *With:* `… ∧ wp.k ≤
es.length ∧ (st'.hardState.Term' = st.durable.term ∨ CutOkLe …)`. *Why:* as `CutOkAt`, for a `Ready` that changes only the
vote (helper c's `durPers_cutLagDrop` at the lag term, `≥ D.term`). *Risk:* a term-changing `Ready` still needs
`CutOkLe` (its Go check stays until D or R).

**Internal (for review).**
- `Protocol/DropWit.lean` (new; helper c's `firstPos`, `DropOk`, `dropW`, `snapCert` (renamed `dropSnapCert`: the etcd cache's `InvStore` declares `snapCert`, which raft's public chain now meets) moved there from `EnterCutDrop`, so the
  `RawNode`'s invariant names them without the cut laws): `dropSnapCertId`, `DropBnds` (the batch's bounds), `DropHeld` (the
  durable state holds the first entry or snapshot), `dropRdy γ D T snap es := ⌜DropBnds⌝ ∗ □ (⌜DropHeld⌝ -∗ dropW γ D
  (firstPos snap es) T ∗ dropSnapCert γ snap T)`, `lagWitD := lagWit ∗ dropRdy` (what the hand-out gives, `readyCut` and
  `readyEnterAtI` carry; `lagWit` itself unchanged). Added to `etc/api/raft.txt` (`InvRawnode`, importable, now imports it).
- `rawDrop γ rs s` (`InvRawnode.lean`), carried in `durTie` (`durTie := durTieS ∗ rawDrop`, `durTieS` the old tie): (1) a
  pending snapshot not lent out is above `rs.dur`'s base, has its restore's commit certificate (`dropSnapCertId`) and
  `dropW rs.dur idx s.term`; (2) under the tie's condition `rs.dur` agrees with `stored` above the boundary; (3) under it,
  if `inprogress ≤ rs.dur.last`, `dropW rs.dur inprogress s.term`. The witness's leader is the truncating/restoring
  message's (`isMessage`), whose term is the node's new term (`AppTrunc`, `SnapLogStep`): no `witE` bound needed.
  Maintenance: `durTie_congr` (two new arguments, `hterm`/`hip`, auto-filled where `omega` finds them), `durTie_app`
  (truncation: the new entry differs from the log's, the log is `stored`'s below `inprogress`, so `rs.dur`'s),
  `durTie_snap` (restore: the snapshot itself if `rs.dur` does not hold it, else the old boundary's or old snapshot's
  witness; replaces `durTie_vac`), `durTie_ack` (`hsn'`, `hterm`, `hip` added), `durTie_intro` (a `Ready`, a restart, a
  start: nothing to drop), `durTie_fresh` (`Hsn`, `Hip` added). Hand-out: `rawDrop_rdy` → `ownRawNodeReady_handout(_at)`'s
  last output is `lagWitD γ id rs.dur (phsNext rs.phs hrd).Term' …`.
- `EnterCutDrop.lean`: `raft_cut_coreG`/`raft_cutQG`/`raft_crash_cutQG` (the cut laws over an abstract durable step),
  `durPers_cutDrop_step`, `durPers_cutLagDrop_step`, `durPers_cutLag_termD`, and the laws the API uses,
  `raft_cutQB`/`raft_crash_cutQB` (term-keeping: `raft_cutQ` when not held, else the drop witness) and
  `raft_cutQLagB`/`raft_crash_cutQLagB` (lag: `raft_cutQLag` when not held, else, at `T1 = S0.term`, the drop witness).

**Not done.** `RawNode.Ready`'s crash law (`ReadyCrashPt`, `CrashOkTV`) still takes `CutOk`; term-changing `Ready`s (D/R).

**Gap (term-changing `Ready`s, the lead's `D.term` refinement).** `rawDrop` bounds the witness's leader by the node's term
(the truncating/restoring message's, `AppTrunc`/`SnapLogStep`); bounding it by `D.term` when `D` holds the batch's first
entry needs the step that wrote `D`'s entry back at the boundary `u`, with its message's F3. That step is not visible at
the `RawNode`: `raft.Step`'s post reports the in-progress boundary only when it moves back (`AppTrunc`), so a `MsgApp`
conflicting exactly at `u` (`min(ip, u) = ip`), an append at `u` after a restore, and a leader's own append at `u` leave no
trace, and the message's `#Hf3` is consumed inside `raft.Step`. Closing it: a raft-internal post on `raft.Step` (the entry
at `offsetInProgress` after the step is the old one, or one of the message's entries with its `msgF3`, or the node's own at
its term), proved in each log-writing branch. Not attempted; the term-changing lag laws keep `CutOkLe`.

**Full build** (VM): green but for KvRaft: its own specs of the removed Go functions (`entsSplit`, `snapSplit`, `holds`;
the sequential driver, expected) and `SplitPlan`'s two `CutOkAt`/`CutOkLag` constructions (the new shapes: drop
`CutOkLe.cutOk Hc …` for the range, add `wp.k ≤ len` and `.inr Hc`), for the kvraft redo. `etc/tcb-report.py --check`
cannot run while KvRaft does not build (it requires every root module built); no axiom or `sorry` was added (diff).

### T3 kvraft proof over the sequential driver (2026-12-01, helper v)

Branch `kvraft-noatomic-t3-v/2026-12-01` (on the lead's `5c6470ee9f`). `kvraft_robust`/`kvraft_udp_robust` and their
`TopLevelDefs` unchanged; no axiom, trusted code or new `sorry`; raft (main tree and copies) untouched.

**The plan, with no log check.** Every image of the sequential driver is a write point raft's laws take as they are:
the snapshot's image is the cut `⟨true, 0, false⟩` (`CutOkAt` by `k = 0`, `CutOkLag` by `L.isSome`); entry image `c`
(`1 ≤ c ≤ len`) the cut `⟨b, c, false⟩`, except, for a `Ready` that keeps the term and the vote, the last one (`c =
len`, all the entries with the old hard state), which enters the batch (`readyEnterAt_live`: the commit lags), the
image after the `Ready` then moving nothing; for a `Ready` that changes the term or the vote every image before the
last is a lag cut (`CutOkLag`, `k ≤ len`), the image after it the enter. `cut_holds` no longer takes `CutOkLe`; the
entry images' contents (`cut_none_ok`) take the entries past the image's log start from raft's facts (`G17`, as the
image after the `Ready` did), not from `entsSplit`.

**Changed (internal).**
- `SplitDefs`: `entImgs B k es` (one image per entry), `splitPre M so k es` (the snapshot's image if any, then
  `entImgs` on it; no `ch`, no cuts), `ReadyImgs` without `∃ cs`; `imgHoldsAt`, `SnapSplitP`, `EntsSplitP`,
  `ChunkCuts`, `snapSplitB`, `chunkBase`, `chunksB`, `write3B` deleted.
- `SplitPlan`: `plan_cuts` (cuts one entry further each), `plan_ents` (the entry images, then the image after the
  `Ready`), `split_plan_none`/`split_plan_snap` over them, `mem_splitPre`; `imgHoldsAt_iff`, `cutOk_snap`, `cutOk_ents`,
  `CutOkLe.cutOk`, `plan_tail`, `plan_tail_cut`, `plan_chunks`, `cutState_none`/`_some`, `saveAfter_hs_old` deleted.
- Specs: `splitImages(before, snap, ents, changed, st)` (no `after` image: returns `splitPre M so k es`),
  `Storage.saveReady` (text only); `entsSplit`, `snapSplit`, `holds` (spec and proof) deleted. Proofs: `splitImages`
  (the `for range` over the entries, `m` a copy of `base`), `Storage.saveReady`, `Replica.run` (the two plan calls).
- Links regenerated (`etc/gen-link.py --kvraft`, `--kvraft-udp`: 157 to 154 results); `etc/copy-part.py --part KvRaft
  --check` clean.

### T3, helper s (2026-12-01): F3 bounds the drop witness by `D.term`; `T3-TEMP` closed

Branch `kvraft-noatomic-t3-s/2026-12-01` (off the lead's `5c6470ee9f`). No axiom, `sorry`, trusted code, `TopLevel*`,
`StepC`/`PState`, kvraft-own or `Sim/` file changed; client-facing raft specs: `ReadyCrashPt` only (ledger). The lead's
argument holds with no gap: every step that writes the in-progress region is a `MsgApp` (its F3) or a leader's own
append (of the node's term), so no route R is needed.

**The raft-internal post (`Spec/go_etcd_io/raft/v3/raft__Step.lean`).** *Today:* `"%Htrunc" ∷ ⌜m.Type' = MsgApp →
AppTrunc m ents s s'⌝`, `AppTrunc` saying only where a truncation moves `offsetInProgress` back. *With:* `"%Htrunc" ∷
⌜StepLog m ents s s'⌝`, `StepLog := (MsgApp → AppTrunc) ∧ (¬ MsgApp → ¬ MsgSnap → LogG s s')`, and `AppTrunc` gains a
second conjunct: every entry `(j, t)` of the log at or above the new `offsetInProgress` (above the boundary) is the old
log's, `offsetInProgress` not moved back, or one of the message's entries (`∃ e ∈ ents, e.Term' = t`), the message not
older than the node (`s.term ≤ m.Term'`). `LogG s s'` (`StepGhostMode.lean`): every entry above the boundary afterwards
is the old log's or of a term at least the node's before the step. *Why:* the `RawNode` must see, at every step, what
was written at or above `offsetInProgress` (helper r's gap). *Risk:* internal (raft's `raft.Step`; `RawNode.Step`'s
client spec unchanged); the post is proved once: `AppTrunc` in `trunc_handle_app` (`maybeAppend`, the new
`plogMaybeAppend_above`), `LogG` in the generic finishers from the model step (`StepC.logG`: only `appAccept` writes
entries not of the node's term; recv is the branch's own message, not an append request) and threaded through
`stepPost`, `TickStep` (`raft__tickElection`), `AdvanceAbsStep`'s and `TracedRawNodeAdvance`'s pending-step posts and
loop invariants.

**`rawDrop` (`InvRawnode.lean`, internal).** Now of node `id` (`durTie γ id rs s`). Clause (3): under the tie's
condition, if `offsetInProgress ≤ D.last`, `∃ T ≤ s.term, dropW D inprogress T ∗ ipTB γ id s T`, where `ipTB` holds
every entry of the log at or above `offsetInProgress` to `T` by F3: `dropTB γ id T t := T ≤ t ∨ ∃ T'' ≥ T, ackFrag γ id
T'' i` (`DropWit.lean`). Clause (1) (a pending snapshot) likewise with `dropTB T x.term'`. Maintenance: `durTie_congr`/
`rawDrop_keep`/`durTie_ack` take `LogG` (the old witness kept: entries of a term at least the node's are `≥ T`);
`durTie_app` takes the message's F3 (`appF3`, from `isRaftMsg`'s `msgF3` and `NetMsgOk.to_app_snap`): without a
truncation the old witness, the message's entries bounded through F3 (`T ≤ s.term ≤ m.Term'`); with one, the new
witness at `m.Term'`, every entry from there the message's; `durTie_snap` takes the snapshot's F3 (`snapF3`), the bound
the message's term.

**The hand-out and the cut.** `dropRdy γ id D T snap es := ⌜DropBnds⌝ ∗ □ (⌜DropHeld⌝ -∗ dropHeldW γ id D T snap es)`,
`dropHeldW := ∃ T' ≤ T, dropW D (firstPos) T' ∗ dropSnapCert snap T' ∗ dropTB γ id T' (firstTerm snap es)`
(`rawDrop_rdy`: the batch's first entry is the log's at `offsetInProgress`, `nextUnstable_head_log`). At the cut
(`EnterCutDrop.lean`): `dropTB_le` (`T ≤ t ≤ S0.term`, `durPers_termAt_le`; or an ack minted, so entered,
`durShares_ackFrag`, so `≤ S0.term`, `durPers`), `dropHeldW_resolve` (the witness and certificate at `S0.term`),
`durPers_cutDropH_step`, `durPers_cutLagDropH_step`; `raft_cutQB`/`raft_crash_cutQB` take the `dropHeldW` form,
`raft_cutQLagB`/`raft_crash_cutQLagB` lose their `T1 = S0.term ∨ CutOkLe` premise. `InvApi.lean`'s `cutOkLag_states`
has no `sorry` (`T3-TEMP` gone) and states the range only.

**`ReadyCrashPt` (`ApiVocab.lean`).** *Today:* its term-keeping disjunct takes `CutOk`. *With:* `(k = 0 ∨ k < es.length)`;
`rawReady_crash` takes the hand-out's `dropRdy` (captured in `RawNode.Ready`'s proofs, `RawNode__ReadyAbs`,
`TracedRawNodeReady`) and cuts through `raft_crash_cutQB`. *Why:* the crash law of a G3 batch. *Risk:* weaker premise,
names kept. **Not done:** the term-first disjunct (`cutAtTV`) and `CrashOkTV` keep `CutOk`: the cut at the `Ready`'s
new term needs a drop-witness form of `durPers_cutTV` (the bound would be the new term, which F3 does not give by
itself), not written.

**Builds (VM):** `Proof.go_etcd_io.raft.v3.Link`, `RaftTla.Proof.go_etcd_io.raft.v3.Link`, `RaftNoAx.…Link`,
`Proof.go_etcd_io.etcd.server.v3.etcdserver.Link`, `…examples.raft.antithesis.Results`; copies by `etc/gen-raft-tla.py`
and `etc/copy-part.py` (KvRaft's copies regenerated; KvRaft itself not built on this branch).

### T3 follow-up, helper tv (2026-12-01): the term-first crash points without `CutOk`

Branch `kvraft-noatomic-t3-tv/2026-12-01` (off the lead's `fc1dde5107`). Ledger: the two 2026-12-01 "helper tv" entries.
No axiom, `sorry`, trusted code, `TopLevel*`, `StepC`/`PState`, kvraft-own or `Sim/` file changed. No fact beyond what the
drop witness gives was needed.

**`ReadyCrashPt` (`ApiVocab.lean`, and `RaftNoAx`'s own copy).** *Today:* its third disjunct (a point that writes the
`Ready`'s term and vote, `cutAtTV`) takes `CutOk S snap es k`. *With:* `(k = 0 ∨ k < es.length)`. *Why:* G3, as helper s's
term-keeping disjunct: a client checks nothing of the log. *Risk:* none for clients (weaker premise, names kept).

**`CrashOkTV` (`NodeApiVocab.lean`).** *Today:* `… ∧ CutOk st.durable snap es wp.k`. *With:* `… ∧ (wp.k = 0 ∨ wp.k <
es.length)`. *Why:* as above, for the node API's `readyEnterAt_crashTV`. *Risk:* none (kvraft constructs no `CrashOkTV`).

**The proof (internal, for review).** The term-first cut through the drop witness is the lag cut raised: where the durable
state `S0` holds the batch's first entry or snapshot, `durPers_cutLagDropH_step` (helper s) gives `durPers (S0.cutLag snap
es k) E0` with its term at most the `Ready`'s `T1` (F3 bounds the witness by `S0.term`); the lag cut's log is the term-first
cut's (`RaftState.cutLag_withTV`), its vote none when its term is raised, so `(T1, V1)` is past it
(`RaftState.cutLag_durTVLe`) and `durPers_raise` lifts it to `S0.cutAtTV T1 V1 snap es k` over the pending maps `Y`
(`durPers_cutYDrop_step`). To reuse the pending vote and campaign bookkeeping, `durPersR_tail`/`durPersR_cut` became
`durPersR_tailG`/`durPersR_cutG` over an abstract step `CutYStep` with a persistent witness (`EnterCut.lean`;
`durPers_cutY_step` is `CutOk`'s, `durPersR_cut` its wrapper), and `raft_cut_coreTV`/`raft_crash_cutQTV` became
`raft_cut_coreTVG`/`raft_crash_cutQTVG` over an abstract step under the slot's promise share (`EnterCutLaws.lean`, the old
names wrappers). `raft_crash_cutQTVB` (`EnterCutDrop.lean`): `CutOk` at `snap' = none, k = 0` or when not held, else the
drop path. `rawReady_crashTV` takes the hand-out's `dropRdy` (which `rawReady_crash` already had); `readyEnterAtI_crashTV`
takes it from `readyEnterAtI`'s `lagWitD`, as `readyEnterAtI_crashCut` does.
